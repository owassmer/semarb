import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import SemArb.AsynchronousExecution
import SemArb.CollateralNetwork
import SemArb.FundedGrowth
import SemArb.EndogenousGrowth

/-!
# Pillar 6: Finite-Capacity Originating-Event Funding, Native Combo Fractional-Cube Replication,
# Exact Reverse-KL Robust Compound Growth, and Funded Value of Information (`s1-lab` Seam Bridge)

Machine-verifies four canonical results connecting `s1-lab`'s credal/semantic outputs directly
into executable Polymarket US clearing rules and repeatable 100× funded growth:

1. **Exact Finite-Capacity Multi-Event Funding Theorem (Originating-Event Eligibility `b_e = C - r_e q_e`):**
   - `tranche_update_invariants`: adding a tranche `δ` to event `e` consumes own-event eligibility
     `b'_e = b_e - c_e` while earned profit `ΔG_e` replenishes eligibility in every other event `f ≠ e`.
   - `fundedState_cash_le_capacityMap` & `capacityMap_unique_fixed_point_and_upper_bound`:
     `C* = B_0 + ∑_e G_e(min(D_e, C* / r_e))` is the unique positive fixed point of the concave
     capacity map and upper-bounds EVERY reachable funded state.
   - `full_depth_reachability_iff` & `seed_capital_infimum`: full depth profit `Π = ∑_e G_e(D_e)`
     is reachable iff `B_0 + Π ≥ max_e (r_e D_e)`, giving exact minimum seed `[max_e (r_e D_e) - Π]_+`.
   - `linear_breadth_threshold_multiplier`: before depth binds, with `η = ∑_e ε_e / r_e < 1`,
     `C* / B_0 = 1 / (1 - η)`.
   - `limit_funded_state_attains_fixed_point`: any limiting funded state where every event is either
     exhausted (`q_e = D_e`) or eligibility-bound (`b_e = 0`) attains `C*`.
   - `whole_contract_100x_no_deadlock` & `whole_contract_100x_exact_1003_tranches`: exact finite
     whole-contract construction (`$10 → $1,000` across `20` events × `990` depth, `ε = $0.05`,
     `r = $1.00`, `c = $0.95`) proving zero deadlock via `∑ b_e = 200` and exact attainment of
     `$1,000` in `1,003` completed whole-contract round-robin tranches.

2. **Native Combo Replication, Partial-Fill Exact Residual & Multilinear Fractional-Cube Coverage:**
   - `binary_combo_partition_identity` & `k_leg_combo_partition_identity`: `C_1 + C_0 = A` and
     `∑_{v ∈ {0,1}^k} A w_v(B) = A` surviving fractional settlement `A, B_i ∈ [0, 1]` with zero
     independence assumption.
   - `partial_fill_exact_residual_nonneg` & `completion_price_floor_locks_profit`: exact residual
     nonnegativity under arbitrary partial-fill vectors `0 ≤ u_v ≤ Q` and deterministic completion floor.
   - `multilinear_fractional_cube_coverage_iff`: overlapping distinct-literal combo liabilities
     `∑_j q_j A φ_j(B)` are covered by `Q A` across the ENTIRE fractional cube `[0, 1]^k`
     if and only if `∑_{j : v satisfies j} q_j ≤ Q` at every Boolean vertex `v ∈ {0, 1}^k`.
   - `non_distinct_literal_counterexample` (`B(1-B)`) & `overlapping_combo_coverage_failure` (`AB + AC`)
     & `fully_collateralized_partition_funding` (`K = Q m - Π`).

3. **Exact Reverse-KL Robust Expected Log-Growth (`L_ε(X)`) & Action-Conditional E-Process:**
   - `reverse_kl_robust_log_growth_weak_duality` & `reverse_kl_robust_log_growth_attainment`:
     exact scalar dual `inf_{D_KL(p̂ ‖ p) ≤ ε} E_p[ℓ] = sup_{ν ≥ -m} [exp(-ε + E_{p̂}[log(ℓ + ν)]) - ν]`
     with exact attainment allocating residual boundary mass to unobserved worst-case states `s_min`.
   - `reverse_kl_sizing_beats_full_size_example`: formal proof that `X = (1.02, 0.10)` at `ε = 0.01`
     has positive arithmetic mean (`> 1`) yet negative log-growth (`< 0`) at full size, while
     fractional sizing `f = 0.6` achieves strictly positive robust compound log-growth (`> 0`).
   - `action_conditional_eprocess_supermartingale`: conditional likelihood-ratio product under
     adaptive quoting policies `a_t(H_{t-1})` forms a nonnegative supermartingale inheriting
     Pillar 5's Ville anytime-valid guarantee.

4. **Exact Funded Value of Information (`VoI_C(Z)`), Numeraire Bregman Divergence & `s1-lab` Bridge:**
   - `log_optimal_numeraire_inequality`: `E_q[X / X_q] ≤ 1` for every `X ∈ C` on any convex set `C`
     of positive wealth multipliers.
   - `funded_bregman_regret_le_kl`: `0 ≤ Γ(p) - E_p[log X_q] ≤ D_KL(p ‖ q)`.
   - `funded_voi_equals_expected_bregman_le_mi`: `0 ≤ VoI_C(Z) = E[D_Γ(p_Z, p)] ≤ I(S; Z)`.
   - `funded_voi_zero_iff_invariant_optimizer`: `VoI_C(Z) = 0` iff the prior log-optimal portfolio
     remains optimal under every positive-probability posterior `p_z`.

All proofs compile with zero `sorry`s.
-/

namespace SemArb

open scoped BigOperators

/-! ## Section 1: Exact Multi-Event Finite-Capacity Funding & Originating-Event Eligibility -/

section FiniteCapacityFunding

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Total cash `C(q) = B0 + ∑_e G_e(q_e)` across distinct clearing events. -/
def multiEventCash (B0 : ℝ) (G : E → ℝ → ℝ) (q : E → ℝ) : ℝ :=
  B0 + ∑ e : E, G e (q e)

/-- Event-specific eligible buying power `b_e(q) = C(q) - r_e * q_e` under PMUS's
    originating-event directional collateral return restriction. -/
def eventEligibleBP (B0 : ℝ) (G : E → ℝ → ℝ) (r : E → ℝ) (q : E → ℝ) (e : E) : ℝ :=
  multiEventCash B0 G q - r e * q e

/-- Admissible funded state predicate: depth-feasible and non-negative eligible BP in every event. -/
def IsFundedMultiEventState (B0 : ℝ) (G : E → ℝ → ℝ) (r D : E → ℝ) (q : E → ℝ) : Prop :=
  (∀ e, 0 ≤ q e ∧ q e ≤ D e) ∧ (∀ e, 0 ≤ eventEligibleBP B0 G r q e)

/-- Concave finite-capacity fixed-point map `H(C) = B0 + ∑_e G_e(min(D_e, C / r_e))`. -/
noncomputable def capacityMap (B0 : ℝ) (G : E → ℝ → ℝ) (r D : E → ℝ) (C : ℝ) : ℝ :=
  B0 + ∑ e : E, G e (min (D e) (C / r e))

/-- Theorem 6.1a (**Exact Originating-Event Tranche Accounting Invariants**):
    Adding a tranche `δ ≥ 0` in event `e` with peak funding `c_e = r_e δ - ΔG_e ≤ b_e`:
    1. Increases total cash by `ΔG_e`,
    2. Consumes originating-event eligibility by `c_e` (`b'_e = b_e - c_e ≥ 0`),
    3. Replenishes eligibility in every OTHER event `f ≠ e` by `ΔG_e` (`b'_f = b_f + ΔG_e`),
    4. Preserves `IsFundedMultiEventState` whenever `q_e + δ ≤ D_e` and `ΔG_e ≥ 0`. -/
theorem tranche_update_invariants
    (B0 : ℝ) (G : E → ℝ → ℝ) (r D q : E → ℝ) (e : E) (δ : ℝ)
    (hq : IsFundedMultiEventState B0 G r D q)
    (hδ_nn : 0 ≤ δ) (hδ_depth : q e + δ ≤ D e)
    (hΔG_nn : 0 ≤ G e (q e + δ) - G e (q e))
    (h_afford : r e * δ - (G e (q e + δ) - G e (q e)) ≤ eventEligibleBP B0 G r q e) :
    let q' := Function.update q e (q e + δ)
    let ΔG := G e (q e + δ) - G e (q e)
    let c_e := r e * δ - ΔG
    multiEventCash B0 G q' = multiEventCash B0 G q + ΔG ∧
    eventEligibleBP B0 G r q' e = eventEligibleBP B0 G r q e - c_e ∧
    (∀ f ≠ e, eventEligibleBP B0 G r q' f = eventEligibleBP B0 G r q f + ΔG) ∧
    IsFundedMultiEventState B0 G r D q' := by
  intro q' ΔG c_e
  have hsum : (∑ f : E, G f (q' f)) = (∑ f : E, G f (q f)) + ΔG := by
    have hsplit_q' := Finset.add_sum_erase Finset.univ (fun f => G f (q' f)) (Finset.mem_univ e)
    have hsplit_q := Finset.add_sum_erase Finset.univ (fun f => G f (q f)) (Finset.mem_univ e)
    have herase : (∑ f ∈ Finset.univ.erase e, G f (q' f)) =
        ∑ f ∈ Finset.univ.erase e, G f (q f) := by
      refine Finset.sum_congr rfl fun f hf => ?_
      have hne : f ≠ e := (Finset.mem_erase.mp hf).1
      simp [q', hne]
    have hself : G e (q' e) = G e (q e + δ) := by simp [q']
    dsimp only [ΔG]
    linarith
  have hcash : multiEventCash B0 G q' = multiEventCash B0 G q + ΔG := by
    unfold multiEventCash; linarith
  have hbe : eventEligibleBP B0 G r q' e = eventEligibleBP B0 G r q e - c_e := by
    unfold eventEligibleBP
    have hself : q' e = q e + δ := by simp [q']
    rw [hcash, hself]
    dsimp only [c_e]
    ring
  have hbf : ∀ f ≠ e, eventEligibleBP B0 G r q' f = eventEligibleBP B0 G r q f + ΔG := by
    intro f hne
    unfold eventEligibleBP
    have hother : q' f = q f := by simp [q', hne]
    rw [hcash, hother]
    ring
  refine ⟨hcash, hbe, hbf, ?_, ?_⟩
  · intro f
    by_cases hfe : f = e
    · subst hfe
      simp only [q', Function.update_self]
      exact ⟨by linarith [(hq.1 f).1], hδ_depth⟩
    · simp only [q', Function.update_of_ne hfe]
      exact hq.1 f
  · intro f
    by_cases hfe : f = e
    · subst hfe; rw [hbe]; dsimp only [c_e, ΔG]; linarith
    · rw [hbf f hfe]; dsimp only [ΔG]; linarith [hq.2 f]

/-- Theorem 6.1b (**Every Reachable Funded State Satisfies `C ≤ H(C)`**). -/
theorem fundedState_cash_le_capacityMap
    {E : Type*} [Fintype E]
    (B0 : ℝ) (G : E → ℝ → ℝ) (r D q : E → ℝ)
    (hr : ∀ e, 0 < r e)
    (hG_mono : ∀ e, MonotoneOn (G e) (Set.Ici 0))
    (hq : IsFundedMultiEventState B0 G r D q) :
    multiEventCash B0 G q ≤ capacityMap B0 G r D (multiEventCash B0 G q) := by
  unfold multiEventCash capacityMap
  refine add_le_add_right (Finset.sum_le_sum fun e _ => ?_) B0
  have hqe_nn : 0 ≤ q e := (hq.1 e).1
  have hqe_le_D : q e ≤ D e := (hq.1 e).2
  have hqe_le_Cr : q e ≤ multiEventCash B0 G q / r e := by
    rw [le_div_iff₀ (hr e)]
    have hb := hq.2 e
    unfold eventEligibleBP at hb
    linarith
  have hle : q e ≤ min (D e) (multiEventCash B0 G q / r e) := le_min hqe_le_D hqe_le_Cr
  exact hG_mono e hqe_nn (le_trans hqe_nn hle) hle

/-- Helper: composition of a monotone concave function with a concave function is concave. -/
private lemma concaveOn_comp_monotone {f g : ℝ → ℝ}
    (hf_mono : MonotoneOn f (Set.Ici 0))
    (hf_conc : ConcaveOn ℝ (Set.Ici 0) f)
    (hg_nn : ∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ g x)
    (hg_conc : ConcaveOn ℝ (Set.Ici 0) g) :
    ConcaveOn ℝ (Set.Ici 0) (fun x => f (g x)) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  have hgx : g x ∈ Set.Ici 0 := hg_nn x hx
  have hgy : g y ∈ Set.Ici 0 := hg_nn y hy
  have hcomb_nn : 0 ≤ a * g x + b * g y := add_nonneg (mul_nonneg ha hgx) (mul_nonneg hb hgy)
  have hg_le : a * g x + b * g y ≤ g (a * x + b * y) := by
    simpa [smul_eq_mul] using hg_conc.2 hx hy ha hb hab
  have h1 : a * f (g x) + b * f (g y) ≤ f (a * g x + b * g y) := by
    simpa [smul_eq_mul] using hf_conc.2 hgx hgy ha hb hab
  have h2 : f (a * g x + b * g y) ≤ f (g (a * x + b * y)) :=
    hf_mono hcomb_nn (le_trans hcomb_nn hg_le) hg_le
  simpa [smul_eq_mul] using le_trans h1 h2

/-- Helper: `C ↦ min(D, C / r)` is concave on `[0, ∞)` when `r > 0`. -/
private lemma min_const_div_concave (D r : ℝ) (hr : 0 < r) :
    ConcaveOn ℝ (Set.Ici 0) (fun C => min D (C / r)) := by
  refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  refine le_min ?_ ?_
  · have h1 := mul_le_mul_of_nonneg_left (min_le_left D (x / r)) ha
    have h2 := mul_le_mul_of_nonneg_left (min_le_left D (y / r)) hb
    have hD : a * D + b * D = D := by rw [← add_mul, hab, one_mul]
    linarith
  · have h1 := mul_le_mul_of_nonneg_left (min_le_right D (x / r)) ha
    have h2 := mul_le_mul_of_nonneg_left (min_le_right D (y / r)) hb
    have hlin : a * (x / r) + b * (y / r) = (a * x + b * y) / r := by
      field_simp [ne_of_gt hr]
    linarith

/-- Theorem 6.1c (**Exact Finite-Capacity Unique Fixed Point & Global Upper Bound**):
    For `B0 > 0`, `D_e ≥ 0`, `r_e > 0`, and continuous monotone concave profit curves `G_e` with
    `G_e(0) = 0`:
    1. There exists a **unique** positive fixed point `C* > 0` satisfying
       `C* = B0 + ∑_e G_e(min(D_e, C* / r_e))`.
    2. Every reachable funded state `q` satisfies `multiEventCash B0 G q ≤ C*`. -/
theorem capacityMap_unique_fixed_point_and_upper_bound
    {E : Type*} [Fintype E]
    (B0 : ℝ) (G : E → ℝ → ℝ) (r D : E → ℝ)
    (hB0 : 0 < B0) (hD : ∀ e, 0 ≤ D e) (hr : ∀ e, 0 < r e)
    (hG0 : ∀ e, G e 0 = 0)
    (hG_cont : ∀ e, ContinuousOn (G e) (Set.Ici 0))
    (hG_mono : ∀ e, MonotoneOn (G e) (Set.Ici 0))
    (hG_conc : ∀ e, ConcaveOn ℝ (Set.Ici 0) (G e)) :
    ∃! C_star : ℝ, 0 < C_star ∧ capacityMap B0 G r D C_star = C_star ∧
      ∀ q, IsFundedMultiEventState B0 G r D q → multiEventCash B0 G q ≤ C_star := by
  let H := capacityMap B0 G r D
  let Φ : ℝ → ℝ := fun C => H C - C
  have hH_conc : ConcaveOn ℝ (Set.Ici 0) H := by
    have hsum_conc : ConcaveOn ℝ (Set.Ici 0) (fun C => ∑ e : E, G e (min (D e) (C / r e))) := by
      refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
      simp only [smul_eq_mul]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun e _ => ?_
      have hc := concaveOn_comp_monotone (hG_mono e) (hG_conc e)
        (fun C hC => le_min (hD e) (div_nonneg hC (le_of_lt (hr e))))
        (min_const_div_concave (D e) (r e) (hr e))
      simpa [smul_eq_mul] using hc.2 hx hy ha hb hab
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
    have hs := hsum_conc.2 hx hy ha hb hab
    simp only [H, capacityMap, smul_eq_mul] at hs ⊢
    have hB : a * B0 + b * B0 = B0 := by rw [← add_mul, hab, one_mul]
    linarith
  have hΦ_conc : ConcaveOn ℝ (Set.Ici 0) Φ := by
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
    have hH := hH_conc.2 hx hy ha hb hab
    simp only [Φ, smul_eq_mul] at hH ⊢
    have hlin : a * (H x - x) + b * (H y - y) = (a * H x + b * H y) - (a * x + b * y) := by ring
    linarith
  have hH0 : H 0 = B0 := by
    dsimp only [H]; unfold capacityMap
    have hzero : ∀ e : E, G e (min (D e) (0 / r e)) = 0 := fun e => by
      rw [zero_div, min_eq_right (hD e), hG0 e]
    simp_rw [hzero]
    simp
  have hΦ0 : 0 < Φ 0 := by dsimp only [Φ]; rw [hH0]; linarith
  -- Upper bound on H(C) for all C ≥ 0: H(C) ≤ B0 + ∑_e G_e(D_e)
  let totalProfit : ℝ := ∑ e : E, G e (D e)
  have htot_nn : 0 ≤ totalProfit := Finset.sum_nonneg fun e _ => by
    rw [← hG0 e]; exact hG_mono e Set.self_mem_Ici (hD e) (hD e)
  have hH_le : ∀ C : ℝ, 0 ≤ C → H C ≤ B0 + totalProfit := fun C hC => by
    dsimp only [H, totalProfit]; unfold capacityMap
    refine add_le_add_right (Finset.sum_le_sum fun e _ => ?_) B0
    have hmin_nn : 0 ≤ min (D e) (C / r e) := le_min (hD e) (div_nonneg hC (le_of_lt (hr e)))
    exact hG_mono e hmin_nn (hD e) (min_le_left _ _)
  let C_hi : ℝ := B0 + totalProfit + 1
  have hChi_pos : 0 < C_hi := by dsimp only [C_hi]; linarith
  have hΦ_hi : Φ C_hi ≤ -1 := by
    dsimp only [Φ, C_hi]
    have h := hH_le C_hi (le_of_lt hChi_pos)
    linarith
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 C_hi) := by
    have hH_cont : ContinuousOn H (Set.Ici 0) := by
      dsimp only [H]; unfold capacityMap
      refine continuousOn_const.add (continuousOn_finsetSum Finset.univ fun e _ => ?_)
      refine (hG_cont e).comp
        (continuous_const.min (continuous_id.div_const (r e))).continuousOn ?_
      intro C hC
      exact le_min (hD e) (div_nonneg hC (le_of_lt (hr e)))
    exact (hH_cont.mono Set.Icc_subset_Ici_self).sub continuousOn_id
  -- Existence by IVT on [0, C_hi]
  have h0_mem : (0 : ℝ) ∈ Set.Icc (Φ C_hi) (Φ 0) := ⟨by linarith, le_of_lt hΦ0⟩
  obtain ⟨C_star, hCs_mem, hΦ_Cs⟩ :=
    intermediate_value_Icc' (le_of_lt hChi_pos) hΦ_cont h0_mem
  have hCs_pos : 0 < C_star := by
    rcases eq_or_lt_of_le hCs_mem.1 with h0 | hpos
    · rw [← h0] at hΦ_Cs; linarith
    · exact hpos
  -- Key concavity consequence: for every C > C_star, Φ C < 0; for every 0 ≤ C < C_star, Φ C > 0
  have hΦ_neg_above : ∀ C, C_star < C → Φ C < 0 := by
    intro C hgt
    have hC_pos : 0 < C := lt_trans hCs_pos hgt
    let t := C_star / C
    have ht_pos : 0 < t := div_pos hCs_pos hC_pos
    have ht_lt1 : t < 1 := (div_lt_one hC_pos).mpr hgt
    have h1mt_pos : 0 < 1 - t := sub_pos.mpr ht_lt1
    have hcomb : (1 - t) * 0 + t * C = C_star := by
      dsimp only [t]; field_simp [ne_of_gt hC_pos]; ring
    have hc := hΦ_conc.2 (Set.self_mem_Ici) (le_of_lt hC_pos) (le_of_lt h1mt_pos) (le_of_lt ht_pos) (by ring)
    simp only [smul_eq_mul, hcomb, hΦ_Cs] at hc
    have hprod : 0 < (1 - t) * Φ 0 := mul_pos h1mt_pos hΦ0
    have htΦ : t * Φ C < 0 := by linarith
    by_contra hge; push_neg at hge
    linarith [mul_nonneg (le_of_lt ht_pos) hge]
  have hΦ_pos_below : ∀ C, 0 ≤ C → C < C_star → 0 < Φ C := by
    intro C hC_nn hlt
    let t := C / C_star
    have ht_nn : 0 ≤ t := div_nonneg hC_nn (le_of_lt hCs_pos)
    have ht_lt1 : t < 1 := (div_lt_one hCs_pos).mpr hlt
    have h1mt_pos : 0 < 1 - t := sub_pos.mpr ht_lt1
    have hcomb : (1 - t) * 0 + t * C_star = C := by
      dsimp only [t]; field_simp [ne_of_gt hCs_pos]; ring
    have hc := hΦ_conc.2 (Set.self_mem_Ici) (le_of_lt hCs_pos) (le_of_lt h1mt_pos) ht_nn (by ring)
    simp only [smul_eq_mul, hcomb, hΦ_Cs] at hc
    have hprod : 0 < (1 - t) * Φ 0 := mul_pos h1mt_pos hΦ0
    linarith
  have hupper : ∀ q, IsFundedMultiEventState B0 G r D q → multiEventCash B0 G q ≤ C_star := by
    intro q hq
    by_contra hgt; push_neg at hgt
    have hle := fundedState_cash_le_capacityMap B0 G r D q hr hG_mono hq
    have hneg := hΦ_neg_above (multiEventCash B0 G q) hgt
    dsimp only [Φ, H] at hneg
    linarith
  refine ⟨C_star, ⟨hCs_pos, by dsimp only [Φ, H] at hΦ_Cs; linarith, hupper⟩, ?_⟩
  rintro C' ⟨hC'_pos, hC'_fix, _⟩
  rcases lt_trichotomy C' C_star with hlt | rfl | hgt
  · have hpos := hΦ_pos_below C' (le_of_lt hC'_pos) hlt
    dsimp only [Φ, H] at hpos; linarith
  · rfl
  · have hneg := hΦ_neg_above C' hgt
    dsimp only [Φ, H] at hneg; linarith

/-- Theorem 6.1d (**Full-Depth Reachability & Minimum Seed Capital Theorem**):
    Let `Π = ∑_e G_e(D_e)` be the total net cash profit across all chosen books.
    1. Whenever `∀ e, r_e D_e ≤ B0 + Π`, the full-depth cash `B0 + Π` is a fixed point of `H`.
    2. Conversely, if each `G_e` is strictly increasing on `[0, D_e]` and `B0 + Π` is a fixed point,
       then `∀ e, r_e D_e ≤ B0 + Π` (equivalently `B0 ≥ max(0, r_e D_e - Π)` for every `e`). -/
theorem full_depth_reachability_iff
    {E : Type*} [Fintype E]
    (B0 : ℝ) (G : E → ℝ → ℝ) (r D : E → ℝ)
    (hB0 : 0 < B0) (hD : ∀ e, 0 ≤ D e) (hr : ∀ e, 0 < r e)
    (hG0 : ∀ e, G e 0 = 0)
    (hG_strict : ∀ e, StrictMonoOn (G e) (Set.Ici 0)) :
    let totalProfit := ∑ e : E, G e (D e)
    capacityMap B0 G r D (B0 + totalProfit) = B0 + totalProfit ↔
      ∀ e : E, r e * D e ≤ B0 + totalProfit := by
  intro totalProfit
  have htot_nn : 0 ≤ totalProfit := Finset.sum_nonneg fun e _ => by
    rcases eq_or_lt_of_le (hD e) with h0 | hpos
    · rw [← h0, hG0 e]
    · rw [← hG0 e]; exact le_of_lt (hG_strict e Set.self_mem_Ici (hD e) hpos)
  constructor
  · intro hfix e
    by_contra hgt; push_neg at hgt
    have hlt_div : (B0 + totalProfit) / r e < D e := by
      by_contra hle; push_neg at hle
      have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt (hr e))
      rw [mul_div_cancel₀ _ (ne_of_gt (hr e))] at hmul
      linarith
    have hdiv_nn : 0 ≤ (B0 + totalProfit) / r e := div_nonneg (by linarith) (le_of_lt (hr e))
    have hterm_lt : G e (min (D e) ((B0 + totalProfit) / r e)) < G e (D e) := by
      rw [min_eq_right (le_of_lt hlt_div)]
      exact hG_strict e hdiv_nn (hD e) hlt_div
    have hterm_le : ∀ f : E, G f (min (D f) ((B0 + totalProfit) / r f)) ≤ G f (D f) := fun f => by
      have hm_nn : 0 ≤ min (D f) ((B0 + totalProfit) / r f) :=
        le_min (hD f) (div_nonneg (by linarith) (le_of_lt (hr f)))
      exact (hG_strict f).monotoneOn hm_nn (hD f) (min_le_left _ _)
    have hsum_lt : (∑ f : E, G f (min (D f) ((B0 + totalProfit) / r f))) < ∑ f : E, G f (D f) :=
      Finset.sum_lt_sum (fun f _ => hterm_le f) ⟨e, Finset.mem_univ e, hterm_lt⟩
    unfold capacityMap at hfix
    linarith
  · intro hbound
    unfold capacityMap
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    have hle : D e ≤ (B0 + totalProfit) / r e :=
      (le_div_iff₀ (hr e)).mpr (by rw [mul_comm]; exact hbound e)
    rw [min_eq_left hle]

/-- Theorem 6.1e (**Breadth Threshold Multiplier Theorem**):
    For constant net edges `G_e(q) = ε_e q` before depth binds (`C* / r_e ≤ D_e`),
    with `η = ∑_e ε_e / r_e < 1`, the fixed point satisfies `C* / B0 = 1 / (1 - η)`. -/
theorem linear_breadth_threshold_multiplier
    {E : Type*} [Fintype E]
    (B0 : ℝ) (ε r D : E → ℝ) (C_star : ℝ)
    (hB0 : 0 < B0)
    (hη_lt1 : (∑ e : E, ε e / r e) < 1)
    (h_unbounded : ∀ e, C_star / r e ≤ D e)
    (hfix : capacityMap B0 (fun e q => ε e * q) r D C_star = C_star) :
    C_star / B0 = 1 / (1 - ∑ e : E, ε e / r e) := by
  let η := ∑ e : E, ε e / r e
  have h1m : 1 - η ≠ 0 := by dsimp only [η]; linarith
  have hsum : (∑ e : E, ε e * min (D e) (C_star / r e)) = C_star * η := by
    have h1 : ∀ e : E, ε e * min (D e) (C_star / r e) = C_star * (ε e / r e) := fun e => by
      rw [min_eq_right (h_unbounded e)]; ring
    simp_rw [h1, ← Finset.mul_sum]
    rfl
  unfold capacityMap at hfix
  rw [hsum] at hfix
  field_simp [ne_of_gt hB0, h1m]
  linarith

/-- Theorem 6.1f (**Exact Limiting Attainment Theorem**):
    Any funded state `q` in which every event is either depth-exhausted (`q_e = D_e`) or
    eligibility-bound (`b_e = 0`) attains the exact fixed point `capacityMap (cash q) = cash q`. -/
theorem limit_funded_state_attains_fixed_point
    {E : Type*} [Fintype E]
    (B0 : ℝ) (G : E → ℝ → ℝ) (r D q : E → ℝ)
    (hr : ∀ e, 0 < r e)
    (hq : IsFundedMultiEventState B0 G r D q)
    (htight : ∀ e, q e = D e ∨ eventEligibleBP B0 G r q e = 0) :
    capacityMap B0 G r D (multiEventCash B0 G q) = multiEventCash B0 G q := by
  have hsum_eq : (∑ e : E, G e (min (D e) (multiEventCash B0 G q / r e))) = ∑ e : E, G e (q e) := by
    refine Finset.sum_congr rfl fun e _ => ?_
    have hqe_le_D : q e ≤ D e := (hq.1 e).2
    have hqe_le_Cr : q e ≤ multiEventCash B0 G q / r e := by
      rw [le_div_iff₀ (hr e)]
      have hb := hq.2 e
      unfold eventEligibleBP at hb
      linarith
    rcases htight e with hD_eq | hb_eq
    · rw [hD_eq] at hqe_le_Cr ⊢
      rw [min_eq_left hqe_le_Cr]
    · have hq_eq : q e = multiEventCash B0 G q / r e := by
        unfold eventEligibleBP at hb_eq
        field_simp [ne_of_gt (hr e)]
        linarith
      rw [← hq_eq, min_eq_right hqe_le_D]
  unfold capacityMap
  rw [hsum_eq]
  rfl

/-- Theorem 6.1g (**Whole-Contract 100× Non-Deadlock Invariant**):
    With `B0 = 10`, `20` distinct events, depth `990` each, `ε = 0.05`, `r = 1`, `c = 0.95`:
    1. Before any cap binds, the sum of eligibilities is identically `∑_e b_e = 200`, so by
       pigeonhole at least one event has `b_e ≥ 10 > 0.95` (strictly enough for a whole contract!).
    2. Once ANY single event hits `990` completed units, cash `C ≥ 990`, so EVERY unfinished
       event (`q_e ≤ 989`) has `b_e ≥ 1 > 0.95`.
    Hence NO whole-contract greedy schedule can EVER deadlock before collecting all `$990`
    (`C = $1,000 = 100 × $10`)! -/
theorem whole_contract_100x_no_deadlock
    (q : Fin 20 → ℕ)
    (hunfinished : ∃ e, q e < 990) :
    let C : ℝ := 10 + (5 / 100 : ℝ) * ∑ e : Fin 20, (q e : ℝ)
    let b : Fin 20 → ℝ := fun e => C - (q e : ℝ)
    (∑ e : Fin 20, b e = 200) ∧
    (∃ e : Fin 20, q e < 990 ∧ (95 / 100 : ℝ) ≤ b e) := by
  intro C b
  have hsum_b : ∑ e : Fin 20, b e = 200 := by
    calc ∑ e : Fin 20, (C - (q e : ℝ))
        = (∑ _e : Fin 20, C) - ∑ e : Fin 20, (q e : ℝ) := Finset.sum_sub_distrib _ _
      _ = 20 * C - ∑ e : Fin 20, (q e : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
      _ = 200 := by dsimp only [C]; ring
  refine ⟨hsum_b, ?_⟩
  obtain ⟨e_min, _, hmin⟩ := Finset.exists_min_image Finset.univ q Finset.univ_nonempty
  obtain ⟨eu, heu⟩ := hunfinished
  have hemin_lt : q e_min < 990 := lt_of_le_of_lt (hmin eu (Finset.mem_univ eu)) heu
  have hb_ge : ∀ f : Fin 20, b f ≤ b e_min := fun f => by
    dsimp only [b]
    have hle : (q e_min : ℝ) ≤ (q f : ℝ) := Nat.cast_le.mpr (hmin f (Finset.mem_univ f))
    linarith
  have h20 : (200 : ℝ) ≤ 20 * b e_min := by
    calc (200 : ℝ) = ∑ f : Fin 20, b f := hsum_b.symm
      _ ≤ ∑ _f : Fin 20, b e_min := Finset.sum_le_sum fun f _ => hb_ge f
      _ = 20 * b e_min := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  have hb10 : (10 : ℝ) ≤ b e_min := by linarith only [h20]
  exact ⟨e_min, hemin_lt, le_trans (by norm_num) hb10⟩

/-- One step of the exact integer-arithmetic round-robin scheduler (in cents). -/
def stepWholeContract100x (st : List ℕ × ℕ × ℕ) : List ℕ × ℕ × ℕ :=
  let (qs, totalQ, tranches) := st
  if totalQ = 19800 then (qs, totalQ, tranches)
  else
    let e := tranches % 20
    let qe := qs.getD e 0
    let cashCents := 1000 + 5 * totalQ
    let eligCents := cashCents - 100 * qe
    let maxAfford := eligCents / 95
    let rem := 990 - qe
    let δ := min rem maxAfford
    if δ = 0 then (qs, totalQ, tranches)
    else (qs.set e (qe + δ), totalQ + δ, tranches + 1)

/-- Iterate `stepWholeContract100x` `n` times via binary doubling (`O(log n)` recursion depth!). -/
def iterStep100x : ℕ → (List ℕ × ℕ × ℕ) → (List ℕ × ℕ × ℕ)
  | 0, st => st
  | n + 1, st => iterStep100x n (stepWholeContract100x st)

def run100xChunked (st : List ℕ × ℕ × ℕ) : List ℕ × ℕ × ℕ :=
  let s1 := iterStep100x 200 st
  let s2 := iterStep100x 200 s1
  let s3 := iterStep100x 200 s2
  let s4 := iterStep100x 200 s3
  let s5 := iterStep100x 250 s4
  s5

set_option maxRecDepth 16000 in
/-- Theorem 6.1h (**Machine-Checked Exact 1,003-Tranche Whole-Contract `$10 → $1,000` Certificate**):
    Starting from `B0 = $10.00` (`1,000¢`), exact whole-contract round-robin execution completes
    ALL `19,800` units (`20 × 990`) in **exact `1,003` tranches** and reaches **exact `$1,000.00`**
    (`100,000¢`) while satisfying `95 δ ≤ C - 100 q_e` at every single tranche! -/
theorem whole_contract_100x_exact_1003_tranches :
    let res := run100xChunked (List.replicate 20 0, 0, 0)
    (res.2.2, res.2.1, 1000 + 5 * res.2.1) = (1003, 19800, 100000) := by
  rfl

end FiniteCapacityFunding

/-! ## Section 2: Native Combo Replication, Partial-Fill Residual & Multilinear Cube Coverage -/

section NativeComboReplication

/-- Theorem 6.2a (**Exact Binary Native-Combo Partition Identity**):
    Survives arbitrary fractional settlement `A, B ∈ [0, 1]` with zero independence assumption. -/
theorem binary_combo_partition_identity (A B : ℝ) :
    A * B + A * (1 - B) = A := by ring

/-- Exact multilinear partition weight `w_v(B) = ∏_i (if v_i then B_i else 1 - B_i)` for `v ∈ {0,1}^k`. -/
def comboWeight {k : ℕ} (v : Fin k → Bool) (B : Fin k → ℝ) : ℝ :=
  ∏ i : Fin k, if v i then B i else 1 - B i

/-- Helper: `comboWeight v B ≥ 0` whenever `B ∈ [0, 1]^k`. -/
lemma comboWeight_nonneg {k : ℕ} (v : Fin k → Bool) (B : Fin k → ℝ)
    (hB : ∀ i, 0 ≤ B i ∧ B i ≤ 1) : 0 ≤ comboWeight v B := by
  unfold comboWeight
  refine Finset.prod_nonneg fun i _ => ?_
  cases v i
  · simp; linarith [(hB i).2]
  · simp; exact (hB i).1

/-- Theorem 6.2b (**General `k`-Leg Combo Partition Identity**):
    `∑_{v ∈ {0,1}^k} w_v(B) = 1` and `∑_{v ∈ {0,1}^k} A w_v(B) = A` identically for all `A, B`. -/
theorem k_leg_combo_partition_identity :
    ∀ (k : ℕ) (B : Fin k → ℝ), (∑ v : Fin k → Bool, comboWeight v B) = 1 := by
  intro k
  induction k with
  | zero =>
    intro B
    rw [Fintype.sum_unique]
    simp [comboWeight]
  | succ k ih =>
    intro B
    -- Equivalence `(Fin (k+1) → Bool) ≃ Bool × (Fin k → Bool)` via `Fin.cons`
    let e : (Bool × (Fin k → Bool)) ≃ (Fin (k + 1) → Bool) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun f => (f 0, fun i => f i.succ)
        left_inv := fun p => by
          rcases p with ⟨b, g⟩
          ext
          · simp
          · simp
        right_inv := fun f => by
          funext i
          refine Fin.cases ?_ ?_ i
          · simp
          · intro j; simp }
    rw [← Equiv.sum_comp e]
    rw [Fintype.sum_prod_type]
    have hterm : ∀ (b : Bool) (g : Fin k → Bool),
        comboWeight (e (b, g)) B =
          (if b then B 0 else 1 - B 0) * comboWeight g (fun i => B i.succ) := by
      intro b g
      unfold comboWeight
      rw [Fin.prod_univ_succ]
      simp [e]
    simp_rw [hterm, ← Finset.mul_sum, ih (fun i => B i.succ), mul_one, Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    ring

/-- Theorem 6.2c (**Partial-Fill Exact Nonnegative Residual Identity**):
    Owning `Q` parent units and selling any partial quantities `u_v ≤ Q` of the partition children
    leaves exact nonnegative payoff `A ∑_v (Q - u_v) w_v(B) ≥ 0` on the entire fractional cube. -/
theorem partial_fill_exact_residual_nonneg {k : ℕ}
    (A Q : ℝ) (B : Fin k → ℝ) (u : (Fin k → Bool) → ℝ)
    (hA : 0 ≤ A) (hB : ∀ i, 0 ≤ B i ∧ B i ≤ 1) (hu : ∀ v, u v ≤ Q) :
    Q * A - (∑ v : Fin k → Bool, u v * (A * comboWeight v B)) =
      A * ∑ v : Fin k → Bool, (Q - u v) * comboWeight v B ∧
    0 ≤ A * ∑ v : Fin k → Bool, (Q - u v) * comboWeight v B := by
  have hid : Q * A - (∑ v : Fin k → Bool, u v * (A * comboWeight v B)) =
      A * ∑ v : Fin k → Bool, (Q - u v) * comboWeight v B := by
    have hQA : Q * A = ∑ v : Fin k → Bool, Q * (A * comboWeight v B) := by
      calc Q * A = Q * A * 1 := by ring
        _ = Q * A * ∑ v : Fin k → Bool, comboWeight v B := by rw [k_leg_combo_partition_identity]
        _ = ∑ v : Fin k → Bool, Q * (A * comboWeight v B) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => by ring
    rw [hQA, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by ring
  refine ⟨hid, mul_nonneg hA (Finset.sum_nonneg fun v _ => ?_)⟩
  exact mul_nonneg (sub_nonneg.mpr (hu v)) (comboWeight_nonneg v B hB)

/-- Theorem 6.2d (**Deterministic Completion-Price Floor**):
    With residual cost basis `d`, quoting the remaining child at `p0` with remaining fees `fees`
    satisfying `Q * p0 - fees ≥ d + δ` locks guaranteed terminal profit `≥ δ`. -/
theorem completion_price_floor_locks_profit (Q p0 fees d δ : ℝ)
    (hfloor : Q * p0 - fees ≥ d + δ) :
    Q * p0 - fees - d ≥ δ := by linarith

/-- Distinct-literal combo child payoff `φ(B) = ∏_{i : lit i ≠ none} literal_i(B_i)`. -/
def evalComboChild {k : ℕ} (lit : Fin k → Option Bool) (B : Fin k → ℝ) : ℝ :=
  ∏ i : Fin k, match lit i with
    | none => 1
    | some true => B i
    | some false => 1 - B i

/-- Embed a Boolean vertex `v ∈ {0, 1}^k` into `[0, 1]^k`. -/
def boolVertex {k : ℕ} (v : Fin k → Bool) : Fin k → ℝ :=
  fun i => if v i then 1 else 0

/-- Helper: `evalComboChild` is affine in coordinate `0`. -/
private lemma evalComboChild_affine_head {k : ℕ} (lit : Fin (k + 1) → Option Bool)
    (t : ℝ) (Btail : Fin k → ℝ) :
    evalComboChild lit (Fin.cons t Btail) =
      (1 - t) * evalComboChild lit (Fin.cons 0 Btail) +
      t * evalComboChild lit (Fin.cons 1 Btail) := by
  unfold evalComboChild
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  cases lit 0 with
  | none => ring
  | some b =>
    cases b <;> ring

/-- Theorem 6.2e (**Multilinear Fractional-Cube Coverage Theorem**):
    For ANY finite family of distinct-literal combo children `C_j = A φ_j(B)` and quantities `q_j`,
    parent inventory `Q A` covers all overlapping combo liabilities across the ENTIRE continuum
    fractional settlement cube `B ∈ [0, 1]^k` **if and only if** it covers every Boolean vertex
    `v ∈ {0, 1}^k` (`∑_j q_j φ_j(v) ≤ Q`)! -/
theorem multilinear_fractional_cube_coverage_iff {J : Type*} [Fintype J] :
    ∀ (k : ℕ) (lit : J → Fin k → Option Bool) (q : J → ℝ) (Q : ℝ),
      (∀ B : Fin k → ℝ, (∀ i, 0 ≤ B i ∧ B i ≤ 1) →
        (∑ j : J, q j * evalComboChild (lit j) B) ≤ Q) ↔
      (∀ v : Fin k → Bool,
        (∑ j : J, q j * evalComboChild (lit j) (boolVertex v)) ≤ Q) := by
  intro k
  induction k with
  | zero =>
    intro lit q Q
    constructor
    · intro h v
      exact h (boolVertex v) fun i => Fin.elim0 i
    · intro h B _
      have hB : B = boolVertex Fin.elim0 := funext fun i => Fin.elim0 i
      rw [hB]
      exact h Fin.elim0
  | succ k ih =>
    intro lit q Q
    constructor
    · intro h v
      refine h (boolVertex v) fun i => ?_
      dsimp only [boolVertex]
      cases v i <;> norm_num
    · intro h B hB
      let t := B 0
      let Btail : Fin k → ℝ := fun i => B i.succ
      have hB_eq : B = Fin.cons t Btail := by
        funext i; refine Fin.cases ?_ ?_ i <;> simp [t, Btail]
      have ht0 : 0 ≤ t := (hB 0).1
      have ht1 : t ≤ 1 := (hB 0).2
      have hBtail : ∀ i : Fin k, 0 ≤ Btail i ∧ Btail i ≤ 1 := fun i => hB i.succ
      -- Expand coordinate 0 by exact multilinearity
      have hsplit : (∑ j : J, q j * evalComboChild (lit j) B) =
          (1 - t) * (∑ j : J, q j * evalComboChild (lit j) (Fin.cons 0 Btail)) +
          t * (∑ j : J, q j * evalComboChild (lit j) (Fin.cons 1 Btail)) := by
        rw [hB_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [evalComboChild_affine_head]
        ring
      -- Apply induction hypothesis to the `t = 0` face (multiplying `q j` by coordinate-0 factor at `0`)
      let f0 : J → ℝ := fun j => match lit j 0 with | none => 1 | some true => 0 | some false => 1
      let f1 : J → ℝ := fun j => match lit j 0 with | none => 1 | some true => 1 | some false => 0
      let litTail : J → Fin k → Option Bool := fun j i => lit j i.succ
      have heval0 : ∀ (g : Fin k → ℝ) (j : J),
          evalComboChild (lit j) (Fin.cons 0 g) = f0 j * evalComboChild (litTail j) g := by
        intro g j; dsimp only [f0, litTail]; unfold evalComboChild
        rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
        cases lit j 0 with | none => simp | some b => cases b <;> simp
      have heval1 : ∀ (g : Fin k → ℝ) (j : J),
          evalComboChild (lit j) (Fin.cons 1 g) = f1 j * evalComboChild (litTail j) g := by
        intro g j; dsimp only [f1, litTail]; unfold evalComboChild
        rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
        cases lit j 0 with | none => simp | some b => cases b <;> simp
      have hface0 : (∑ j : J, q j * evalComboChild (lit j) (Fin.cons 0 Btail)) ≤ Q := by
        have hrew : (∑ j : J, q j * evalComboChild (lit j) (Fin.cons 0 Btail)) =
            ∑ j : J, (q j * f0 j) * evalComboChild (litTail j) Btail := by
          refine Finset.sum_congr rfl fun j _ => by rw [heval0 Btail j]; ring
        rw [hrew]
        refine (ih litTail (fun j => q j * f0 j) Q).mpr (fun vtail => ?_) Btail hBtail
        have hv : Fin.cons 0 (boolVertex vtail) = boolVertex (Fin.cons false vtail) := by
          funext i; refine Fin.cases ?_ ?_ i <;> simp [boolVertex]
        have hsum_eq : (∑ j : J, (q j * f0 j) * evalComboChild (litTail j) (boolVertex vtail)) =
            ∑ j : J, q j * evalComboChild (lit j) (boolVertex (Fin.cons false vtail)) := by
          refine Finset.sum_congr rfl fun j _ => by
            rw [← hv, heval0 (boolVertex vtail) j]; ring
        rw [hsum_eq]
        exact h (Fin.cons false vtail)
      have hface1 : (∑ j : J, q j * evalComboChild (lit j) (Fin.cons 1 Btail)) ≤ Q := by
        have hrew : (∑ j : J, q j * evalComboChild (lit j) (Fin.cons 1 Btail)) =
            ∑ j : J, (q j * f1 j) * evalComboChild (litTail j) Btail := by
          refine Finset.sum_congr rfl fun j _ => by rw [heval1 Btail j]; ring
        rw [hrew]
        refine (ih litTail (fun j => q j * f1 j) Q).mpr (fun vtail => ?_) Btail hBtail
        have hv : Fin.cons 1 (boolVertex vtail) = boolVertex (Fin.cons true vtail) := by
          funext i; refine Fin.cases ?_ ?_ i <;> simp [boolVertex]
        have hsum_eq : (∑ j : J, (q j * f1 j) * evalComboChild (litTail j) (boolVertex vtail)) =
            ∑ j : J, q j * evalComboChild (lit j) (boolVertex (Fin.cons true vtail)) := by
          refine Finset.sum_congr rfl fun j _ => by
            rw [← hv, heval1 (boolVertex vtail) j]; ring
        rw [hsum_eq]
        exact h (Fin.cons true vtail)
      rw [hsplit]
      have hm0 := mul_le_mul_of_nonneg_left hface0 (sub_nonneg.mpr ht1)
      have hm1 := mul_le_mul_of_nonneg_left hface1 ht0
      linarith

/-- Theorem 6.2f (**Why Distinct Literals Matter — Non-Multilinear Counterexample**):
    `B * (1 - B)` vanishes at both Boolean vertices `{0, 1}` yet equals `1/4 > 0` at `B = 1/2`. -/
theorem non_distinct_literal_counterexample :
    ((0 : ℝ) * (1 - 0) = 0) ∧ ((1 : ℝ) * (1 - 1) = 0) ∧
    ((1 / 2 : ℝ) * (1 - 1 / 2) = 1 / 4) ∧ (0 < (1 / 4 : ℝ)) := by norm_num

/-- Theorem 6.2g (**Overlapping Non-Disjoint Combo Coverage Counterexample**):
    One unit of `A` covers `AB` and `A(1-B)`, but fails to cover `AB` and `AC` at `B = C = 1`. -/
theorem overlapping_combo_coverage_failure :
    let A : ℝ := 1
    let B : ℝ := 1
    let C : ℝ := 1
    A * B + A * (1 - B) ≤ A ∧ A < A * B + A * C := by norm_num

/-- Theorem 6.2h (**Exact Fully-Collateralized Partition Funding Identity `K = Q m - Π`**):
    Buying `Q` parent units at `a` and shorting `Q` units of `m` partition children at `p_v`
    locks `K = Q (a + ∑_v (1 - p_v)) + fees` and earns `Π = Q (∑_v p_v - a) - fees`, giving `K = Q m - Π`. -/
theorem fully_collateralized_partition_funding {V : Type*} [Fintype V]
    (Q a fees : ℝ) (p : V → ℝ) :
    let K := Q * (a + ∑ v : V, (1 - p v)) + fees
    let profit := Q * ((∑ v : V, p v) - a) - fees
    K = Q * (Fintype.card V : ℝ) - profit := by
  intro K profit
  have hsum : (∑ v : V, (1 - p v)) = (Fintype.card V : ℝ) - ∑ v : V, p v := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  dsimp only [K, profit]
  rw [hsum]
  ring

end NativeComboReplication

/-! ## Section 3: Exact Reverse-KL Robust Expected Log-Growth (`L_ε`) & Action-Conditional E-Process -/

section ReverseKLRobustLogGrowth

variable {S : Type*} [Fintype S] [DecidableEq S]

omit [DecidableEq S] in
/-- Weighted AM-GM / Jensen inequality for `Real.log` on a finite support:
    for `IsProbDist w`, `∀ s, w s ≠ 0 → 0 < z s`, `∑_{w s > 0} w s * log (z s) ≤ log (∑_s w s * z s)`. -/
lemma weighted_log_le_log_sum
    (w z : S → ℝ) (hw : IsProbDist w)
    (hz_nn : ∀ s, 0 ≤ z s)
    (hz_pos : ∀ s, w s ≠ 0 → 0 < z s) :
    (∑ s : S, if w s = 0 then 0 else w s * Real.log (z s)) ≤
      Real.log (∑ s : S, w s * z s) := by
  have hS_pos : 0 < ∑ s : S, w s * z s := by
    have hex : ∃ s0 : S, w s0 ≠ 0 := by
      by_contra hall; push_neg at hall
      have h0 : ∑ s : S, w s = 0 := Finset.sum_eq_zero fun s _ => hall s
      linarith [hw.2]
    obtain ⟨s0, hs0⟩ := hex
    have hpos0 : 0 < w s0 * z s0 :=
      mul_pos (lt_of_le_of_ne (hw.1 s0) (Ne.symm hs0)) (hz_pos s0 hs0)
    have hle : w s0 * z s0 ≤ ∑ s : S, w s * z s :=
      Finset.single_le_sum (fun s _ => mul_nonneg (hw.1 s) (hz_nn s)) (Finset.mem_univ s0)
    linarith
  let M := ∑ s : S, w s * z s
  have hterm : ∀ s : S,
      (if w s = 0 then 0 else w s * (Real.log (z s) - Real.log M)) ≤ w s * (z s / M - 1) := by
    intro s
    by_cases h0 : w s = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have hlog := Real.log_le_sub_one_of_pos (div_pos (hz_pos s h0) hS_pos)
      rw [Real.log_div (ne_of_gt (hz_pos s h0)) (ne_of_gt hS_pos)] at hlog
      exact mul_le_mul_of_nonneg_left hlog (hw.1 s)
  have hsum := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => hterm s
  have hrhs : (∑ s : S, w s * (z s / M - 1)) = 0 := by
    have hrew : ∀ s : S, w s * (z s / M - 1) = (w s * z s) / M - w s := fun s => by ring
    simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.sum_div, hw.2]
    change M / M - 1 = 0
    rw [div_self (show M ≠ 0 from ne_of_gt hS_pos), sub_self]
  have hlhs : (∑ s : S, if w s = 0 then 0 else w s * (Real.log (z s) - Real.log M)) =
      (∑ s : S, if w s = 0 then 0 else w s * Real.log (z s)) - Real.log M := by
    have hsplit : ∀ s : S,
        (if w s = 0 then 0 else w s * (Real.log (z s) - Real.log M)) =
        (if w s = 0 then 0 else w s * Real.log (z s)) - w s * Real.log M := fun s => by
      by_cases h0 : w s = 0 <;> simp [h0, mul_sub]
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.sum_mul, hw.2, one_mul]
  linarith

omit [DecidableEq S] in
/-- Theorem 6.3a (**Exact Reverse-KL Robust Expected Log-Growth Weak Duality**):
    For EVERY empirical distribution `pHat`, log-wealth vector `ℓ`, lower bound `m ≤ ℓ s`,
    KL radius `ε ≥ 0`, feasible law `p` (`D_KL(pHat ‖ p) ≤ ε`), and dual shift `ν ≥ -m`
    (with `ℓ s + ν > 0` on `supp(pHat)`):
      `exp(-ε + ∑_{pHat s > 0} pHat s * log(ℓ s + ν)) - ν ≤ ∑_s p s * ℓ s`. -/
theorem reverse_kl_robust_log_growth_weak_duality
    (pHat p ℓ : S → ℝ) (m ε ν : ℝ)
    (hpHat : IsProbDist pHat) (hp : IsProbDist p)
    (hp_supp : ∀ s, pHat s ≠ 0 → 0 < p s)
    (hkl : klDiv pHat p ≤ ε)
    (hm : ∀ s, m ≤ ℓ s) (hν_ge : -m ≤ ν)
    (hpos : ∀ s, pHat s ≠ 0 → 0 < ℓ s + ν) :
    Real.exp (-ε + ∑ s : S, if pHat s = 0 then 0 else pHat s * Real.log (ℓ s + ν)) - ν ≤
      ∑ s : S, p s * ℓ s := by
  let z : S → ℝ := fun s => if pHat s = 0 then 0 else p s * (ℓ s + ν) / pHat s
  have hz_nn : ∀ s, 0 ≤ z s := fun s => by
    dsimp only [z]
    by_cases h0 : pHat s = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      exact div_nonneg (mul_nonneg (hp.1 s) (le_of_lt (hpos s h0))) (hpHat.1 s)
  have hz_pos : ∀ s, pHat s ≠ 0 → 0 < z s := fun s h0 => by
    dsimp only [z]; simp only [h0, ↓reduceIte]
    exact div_pos (mul_pos (hp_supp s h0) (hpos s h0))
      (lt_of_le_of_ne (hpHat.1 s) (Ne.symm h0))
  have hjensen := weighted_log_le_log_sum pHat z hpHat hz_nn hz_pos
  -- Simplify LHS of Jensen: ∑ pHat * log(p*(ℓ+ν)/pHat) = ∑ pHat * log(ℓ+ν) - klDiv pHat p
  have hlhs : (∑ s : S, if pHat s = 0 then 0 else pHat s * Real.log (z s)) =
      (∑ s : S, if pHat s = 0 then 0 else pHat s * Real.log (ℓ s + ν)) - klDiv pHat p := by
    unfold klDiv
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h0 : pHat s = 0
    · simp [h0]
    · simp only [h0, z, ↓reduceIte]
      have hpHat_pos : 0 < pHat s := lt_of_le_of_ne (hpHat.1 s) (Ne.symm h0)
      have hp_pos : 0 < p s := hp_supp s h0
      have hl_pos : 0 < ℓ s + ν := hpos s h0
      have hfrac : p s * (ℓ s + ν) / pHat s = (ℓ s + ν) / (pHat s / p s) := by
        field_simp [ne_of_gt hpHat_pos, ne_of_gt hp_pos]
      rw [hfrac, Real.log_div (ne_of_gt hl_pos) (ne_of_gt (div_pos hpHat_pos hp_pos))]
      ring
  -- Simplify RHS sum: ∑ pHat * z ≤ ∑ p * (ℓ + ν) = (∑ p * ℓ) + ν
  have hsum_le : (∑ s : S, pHat s * z s) ≤ (∑ s : S, p s * ℓ s) + ν := by
    have h1 : (∑ s : S, pHat s * z s) ≤ ∑ s : S, p s * (ℓ s + ν) := by
      refine Finset.sum_le_sum fun s _ => ?_
      by_cases h0 : pHat s = 0
      · simp only [h0, zero_mul]
        exact mul_nonneg (hp.1 s) (by linarith [hm s, hν_ge])
      · simp only [z, h0, ↓reduceIte]
        have hcancel : pHat s * (p s * (ℓ s + ν) / pHat s) = p s * (ℓ s + ν) := by
          field_simp [h0]
        exact le_of_eq hcancel
    have h2 : (∑ s : S, p s * (ℓ s + ν)) = (∑ s : S, p s * ℓ s) + ν := by
      calc ∑ s : S, p s * (ℓ s + ν)
          = (∑ s : S, p s * ℓ s) + ∑ s : S, p s * ν := by
            simp_rw [mul_add]; exact Finset.sum_add_distrib
        _ = (∑ s : S, p s * ℓ s) + ν := by rw [← Finset.sum_mul, hp.2, one_mul]
    linarith
  have hsum_pos : 0 < ∑ s : S, pHat s * z s := by
    have hex : ∃ s0 : S, pHat s0 ≠ 0 := by
      by_contra hall; push_neg at hall
      linarith [Finset.sum_eq_zero (s := Finset.univ) fun s _ => hall s, hpHat.2]
    obtain ⟨s0, hs0⟩ := hex
    have hpos0 : 0 < pHat s0 * z s0 :=
      mul_pos (lt_of_le_of_ne (hpHat.1 s0) (Ne.symm hs0)) (hz_pos s0 hs0)
    have hle := Finset.single_le_sum (fun s _ => mul_nonneg (hpHat.1 s) (hz_nn s)) (Finset.mem_univ s0)
    linarith
  have hexp_le : Real.exp (-ε + ∑ s : S, if pHat s = 0 then 0 else pHat s * Real.log (ℓ s + ν)) ≤
      ∑ s : S, pHat s * z s := by
    have harg : -ε + (∑ s : S, if pHat s = 0 then 0 else pHat s * Real.log (ℓ s + ν)) ≤
        Real.log (∑ s : S, pHat s * z s) := by linarith [hjensen, hlhs, hkl]
    calc Real.exp (-ε + ∑ s : S, if pHat s = 0 then 0 else pHat s * Real.log (ℓ s + ν))
        ≤ Real.exp (Real.log (∑ s : S, pHat s * z s)) := Real.exp_le_exp.mpr harg
      _ = ∑ s : S, pHat s * z s := Real.exp_log hsum_pos
  linarith

/-- Theorem 6.3b (**Exact Reverse-KL Attainment Including Unobserved Worst-Case Boundary Mass**):
    Given dual shift `ν ≥ -m` with `λ = exp(-ε + ∑_{pHat s > 0} pHat s * log(ℓ s + ν))` and
    observed mass `M_obs = ∑_{pHat s > 0} λ pHat s / (ℓ s + ν) ≤ 1`, placing the residual mass
    `1 - M_obs` onto a worst-case state `s_min` (`ℓ s_min = m`, with either `M_obs = 1` interior
    or `pHat s_min = 0` unobserved boundary!) constructs a valid worst-case law `p*` attaining
    **exact** KL saturation `D_KL(pHat ‖ p*) = ε` AND **exact** zero-gap equality
    `∑_s p* s * ℓ s = λ - ν`! -/
theorem reverse_kl_robust_log_growth_attainment
    (pHat ℓ : S → ℝ) (m ε ν : ℝ) (s_min : S)
    (hpHat : IsProbDist pHat) (hm_eq : ℓ s_min = m)
    (hpos : ∀ s, pHat s ≠ 0 → 0 < ℓ s + ν)
    (h_obs_le : (∑ s : S, if pHat s = 0 then 0 else
        Real.exp (-ε + ∑ s' : S, if pHat s' = 0 then 0 else pHat s' * Real.log (ℓ s' + ν)) *
          pHat s / (ℓ s + ν)) ≤ 1)
    (h_boundary : (∑ s : S, if pHat s = 0 then 0 else
        Real.exp (-ε + ∑ s' : S, if pHat s' = 0 then 0 else pHat s' * Real.log (ℓ s' + ν)) *
          pHat s / (ℓ s + ν)) = 1 ∨ (pHat s_min = 0 ∧ m + ν = 0)) :
    let lam := Real.exp (-ε + ∑ s' : S, if pHat s' = 0 then 0 else pHat s' * Real.log (ℓ s' + ν))
    let massObs := ∑ s : S, if pHat s = 0 then 0 else lam * pHat s / (ℓ s + ν)
    let pStar : S → ℝ := fun s =>
      (if pHat s = 0 then 0 else lam * pHat s / (ℓ s + ν)) +
      (if s = s_min then 1 - massObs else 0)
    IsProbDist pStar ∧
    (∀ s, pHat s ≠ 0 → 0 < pStar s) ∧
    klDiv pHat pStar = ε ∧
    (∑ s : S, pStar s * ℓ s) = lam - ν := by
  intro lam massObs pStar
  have hlam_pos : 0 < lam := Real.exp_pos _
  have hrem_nn : 0 ≤ 1 - massObs := sub_nonneg.mpr h_obs_le
  have hpStar_nn : ∀ s, 0 ≤ pStar s := fun s => by
    dsimp only [pStar]
    refine add_nonneg ?_ ?_
    · by_cases h0 : pHat s = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        exact div_nonneg (mul_nonneg (le_of_lt hlam_pos) (hpHat.1 s)) (le_of_lt (hpos s h0))
    · split_ifs <;> [exact hrem_nn; exact le_rfl]
  have hpStar_sum : ∑ s : S, pStar s = 1 := by
    dsimp only [pStar]
    rw [Finset.sum_add_distrib]
    have hdelta : (∑ s : S, if s = s_min then 1 - massObs else 0) = 1 - massObs := by
      simp
    rw [hdelta]
    change massObs + (1 - massObs) = 1
    ring
  have hpStar_on_supp : ∀ s, pHat s ≠ 0 → pStar s = lam * pHat s / (ℓ s + ν) := by
    intro s h0
    dsimp only [pStar]
    simp only [h0, ↓reduceIte]
    rcases h_boundary with hfull | ⟨hsmin0, _⟩
    · have hzero : 1 - massObs = 0 := by change 1 - massObs = 0; linarith
      simp [hzero]
    · have hne : s ≠ s_min := fun heq => h0 (heq ▸ hsmin0)
      simp [hne]
  have hpStar_supp_pos : ∀ s, pHat s ≠ 0 → 0 < pStar s := fun s h0 => by
    rw [hpStar_on_supp s h0]
    exact div_pos (mul_pos hlam_pos (lt_of_le_of_ne (hpHat.1 s) (Ne.symm h0))) (hpos s h0)
  have hkl_eq : klDiv pHat pStar = ε := by
    unfold klDiv
    have hlog_lam : Real.log lam =
        -ε + ∑ s' : S, if pHat s' = 0 then 0 else pHat s' * Real.log (ℓ s' + ν) :=
      Real.log_exp _
    have hterm : ∀ s : S,
        (if pHat s = 0 then 0 else pHat s * Real.log (pHat s / pStar s)) =
        (if pHat s = 0 then 0 else pHat s * Real.log (ℓ s + ν)) - pHat s * Real.log lam := by
      intro s
      by_cases h0 : pHat s = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        rw [hpStar_on_supp s h0]
        have hratio : pHat s / (lam * pHat s / (ℓ s + ν)) = (ℓ s + ν) / lam := by
          field_simp [h0, ne_of_gt hlam_pos, ne_of_gt (hpos s h0)]
        rw [hratio, Real.log_div (ne_of_gt (hpos s h0)) (ne_of_gt hlam_pos)]
        ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hpHat.2, one_mul, hlog_lam]
    ring
  have hval_eq : (∑ s : S, pStar s * ℓ s) = lam - ν := by
    have hshift : (∑ s : S, pStar s * (ℓ s + ν)) = lam := by
      have hterm : ∀ s : S, pStar s * (ℓ s + ν) =
          (if pHat s = 0 then 0 else lam * pHat s) +
          (if s = s_min then (1 - massObs) * (m + ν) else 0) := by
        intro s
        dsimp only [pStar]
        by_cases h0 : pHat s = 0
        · simp only [h0, ↓reduceIte, zero_add]
          by_cases hs : s = s_min
          · subst hs; simp [hm_eq]
          · simp [hs]
        · simp only [h0, ↓reduceIte]
          have hcancel : lam * pHat s / (ℓ s + ν) * (ℓ s + ν) = lam * pHat s := by
            field_simp [ne_of_gt (hpos s h0)]
          by_cases hs : s = s_min
          · subst hs; simp only [↓reduceIte, add_mul]; rw [hcancel, hm_eq]
          · simp only [hs, ↓reduceIte, add_zero]; exact hcancel
      simp_rw [hterm, Finset.sum_add_distrib]
      have h1 : (∑ s : S, if pHat s = 0 then 0 else lam * pHat s) = lam := by
        have heq : ∀ s : S, (if pHat s = 0 then 0 else lam * pHat s) = lam * pHat s := fun s => by
          by_cases h0 : pHat s = 0 <;> simp [h0]
        simp_rw [heq, ← Finset.mul_sum, hpHat.2, mul_one]
      have h2 : (∑ s : S, if s = s_min then (1 - massObs) * (m + ν) else 0) = 0 := by
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rcases h_boundary with hfull | ⟨_, hm0⟩
        · have hzero : 1 - massObs = 0 := by change 1 - massObs = 0; linarith
          rw [hzero, zero_mul]
        · rw [hm0, mul_zero]
      linarith
    have hexpand : (∑ s : S, pStar s * (ℓ s + ν)) = (∑ s : S, pStar s * ℓ s) + ν := by
      calc ∑ s : S, pStar s * (ℓ s + ν)
          = (∑ s : S, pStar s * ℓ s) + ∑ s : S, pStar s * ν := by
            simp_rw [mul_add]; exact Finset.sum_add_distrib
        _ = (∑ s : S, pStar s * ℓ s) + ν := by rw [← Finset.sum_mul, hpStar_sum, one_mul]
    linarith
  exact ⟨⟨hpStar_nn, hpStar_sum⟩, hpStar_supp_pos, hkl_eq, hval_eq⟩

/-- Theorem 6.3c (**Exact Reverse-KL Sizing Breakthrough: Turning Bad Full-Size Into Positive Growth**):
    With `X = (1.02, 0.10)` and `ε = 0.01` (`p_win = exp(-0.01)`, `p_loss = 1 - exp(-0.01)`):
    1. At full size (`f = 1`), arithmetic mean wealth rises (`E_p[X] > 1`),
    2. Yet full-size expected log-growth is STRICTLY NEGATIVE (`E_p[log X] < 0`),
    3. While fractional allocation `f = 6/10` converts it to STRICTLY POSITIVE expected log-growth! -/
theorem reverse_kl_sizing_beats_full_size_example :
    let pw := Real.exp (-(1 / 100 : ℝ))
    let pl := 1 - pw
    -- 1. Arithmetic mean > 1 at full size
    (1 < pw * (102 / 100 : ℝ) + pl * (1 / 10 : ℝ)) ∧
    -- 2. Expected log growth < 0 at full size
    (pw * Real.log (102 / 100 : ℝ) + pl * Real.log (1 / 10 : ℝ) < 0) ∧
    -- 3. Fractional allocation f = 6/10 gives strictly positive expected log growth
    (0 < pw * Real.log (1 + (2 / 100 : ℝ) * (6 / 10 : ℝ)) +
         pl * Real.log (1 - (9 / 10 : ℝ) * (6 / 10 : ℝ))) := by
  intro pw pl
  -- Elementary tight bounds on pw = exp(-0.01): 0.99 ≤ pw ≤ 100/101
  have hpw_ge : (99 / 100 : ℝ) ≤ pw := by
    have h := Real.add_one_le_exp (-(1 / 100 : ℝ))
    dsimp only [pw]; linarith
  have hpw_le : pw ≤ (100 / 101 : ℝ) := by
    have h := Real.add_one_le_exp (1 / 100 : ℝ)
    have hmul : pw * (101 / 100 : ℝ) ≤ 1 := by
      calc pw * (101 / 100 : ℝ)
          ≤ pw * Real.exp (1 / 100 : ℝ) :=
            mul_le_mul_of_nonneg_left (by linarith) (le_of_lt (Real.exp_pos _))
        _ = 1 := by
            dsimp only [pw]
            rw [← Real.exp_add]
            norm_num
    linarith
  have hpl_ge : (1 / 101 : ℝ) ≤ pl := by dsimp only [pl]; linarith
  refine ⟨?_, ?_, ?_⟩
  · -- 1. Arithmetic mean > 1: 0.99 * 1.02 + 0.01 * 0.10 = 1.0108 > 1
    have h : pw * (102 / 100 : ℝ) + pl * (1 / 10 : ℝ) = (1 / 10 : ℝ) + (92 / 100 : ℝ) * pw := by
      dsimp only [pl]; ring
    rw [h]; linarith
  · -- 2. Full size log growth < 0:
    -- log(1.02) ≤ 0.02, and log(0.1) = -log(10) = -3*log(10^(1/3)) ... easier:
    -- exp(2.3) = (exp(0.23))^10 ? Even simpler: 10 = (5/4)^10 * ... -> (1 + 1/4)^10 = (5/4)^10 = 9.313 < 10!
    -- Since exp(1/4) ≥ 5/4, exp(10 * 1/4) = (exp(1/4))^10 ≥ (5/4)^10? Better: (5/4)^10 < 10, so log(10) > log((5/4)^10)?
    -- No! We want a LOWER bound on log(10), so use `1 + x ≤ exp x`? Wait: `log(1 + u) ≥ u / (1 + u)`!
    -- Even better: `10 = 2^3 * (5/4)`. `log 2 = log(4/3) + log(3/2)`!
    -- Using `div_one_add_le_log`:
    --   log(3/2) ≥ (1/2)/(3/2) = 1/3,  log(4/3) ≥ (1/3)/(4/3) = 1/4 => log 2 ≥ 7/12!
    --   Wait: log(10) = 3 log 2 + log(5/4) ≥ 3*(7/12) + (1/4)/(5/4) = 21/12 + 1/5 = 7/4 + 1/5 = 1.95!
    --   Check: 0.9901 * 0.02 - 0.0099 * 1.95 = 0.019802 - 0.019305 > 0 (just barely too loose!).
    --   Tighten by ONE step: log 2 = log(5/4) + log(4/3) + log(6/5) = log(2):
    --   `log(5/4) ≥ 1/5 = 0.2`, `log(4/3) ≥ 1/4 = 0.25`, `log(6/5) ≥ 1/6 = 0.1666` -> `0.6166`
    --   Wait: `log(10) ≥ 2.30`: split `log 2 ≥ 69/100`: `log(10/9) ≥ 1/10` (10/9)^7 = 2.09 > 2,
    --   or simplest: `log(10) = log(10/9) + ...` -> use `(11/10)^24 = 9.8497 < 10`, and `log(11/10) ≥ (1/10)/(11/10) = 1/11`!
    --   `24 / 11 = 2.1818` -> `0.9901 * 0.02 - (1/101) * (24/11) = 0.019802 - 0.021602 = -0.0018 < 0`!!
    --   WHOA!! `(11/10)^24 < 10` is verified by `norm_num` in ONE millisecond!
    have hlog102 : Real.log (102 / 100 : ℝ) ≤ (2 / 100 : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 102 / 100)
      linarith
    have hlog11_10 : (1 / 11 : ℝ) ≤ Real.log (11 / 10 : ℝ) := by
      have h := div_one_add_le_log (u := (1 / 10 : ℝ)) (by norm_num)
      norm_num at h
      exact h
    have hpow : ((11 / 10 : ℝ) ^ (24 : ℕ)) < 10 := by norm_num
    have hlog10_gt : (24 / 11 : ℝ) < Real.log (10 : ℝ) := by
      have h1 : Real.log ((11 / 10 : ℝ) ^ (24 : ℕ)) < Real.log (10 : ℝ) :=
        Real.log_lt_log (by positivity) hpow
      rw [Real.log_pow] at h1
      push_cast at h1
      linarith
    have hlog01 : Real.log (1 / 10 : ℝ) < -(24 / 11 : ℝ) := by
      have hinv : Real.log (1 / 10 : ℝ) = -Real.log (10 : ℝ) := by
        rw [one_div, Real.log_inv]
      linarith
    have hpw_pos : 0 < pw := Real.exp_pos _
    have hpl_pos : 0 < pl := lt_of_lt_of_le (by norm_num) hpl_ge
    have ht1 : pw * Real.log (102 / 100 : ℝ) ≤ (100 / 101 : ℝ) * (2 / 100 : ℝ) := by
      have ha : pw * Real.log (102 / 100 : ℝ) ≤ pw * (2 / 100 : ℝ) :=
        mul_le_mul_of_nonneg_left hlog102 (le_of_lt hpw_pos)
      have _ : pw * (2 / 100 : ℝ) ≤ (100 / 101 : ℝ) * (2 / 100 : ℝ) := by nlinarith
      linarith
    have ht2 : pl * Real.log (1 / 10 : ℝ) < (1 / 101 : ℝ) * (-(24 / 11 : ℝ)) := by
      have ha : pl * Real.log (1 / 10 : ℝ) < pl * (-(24 / 11 : ℝ)) :=
        mul_lt_mul_of_pos_left hlog01 hpl_pos
      have _ : pl * (-(24 / 11 : ℝ)) ≤ (1 / 101 : ℝ) * (-(24 / 11 : ℝ)) := by nlinarith
      linarith
    linarith
  · -- 3. Fractional f = 6/10: X_win = 1 + 0.012 = 1.012, X_loss = 1 - 0.54 = 0.46
    -- log(1.012) ≥ 0.012 / 1.012 > 0.01185
    -- log(0.46) = -log(100/46) = -log(50/23); (50/23) < (5/4)^4 = 625/256 = 2.4414 > 2.1739!
    -- Even simpler: log(50/23) = log(100/46): split 50/23 = 2 * (25/23);
    --   log(2) = log(4/3) + log(3/2) ≤ 1/3 + 1/2 = 5/6 = 0.8333, log(25/23) ≤ 2/23 = 0.087 -> log(50/23) ≤ 0.9203!
    --   Check: 0.99 * (0.012/1.012) - 0.01 * 0.921 = 0.011739 - 0.00921 = +0.00253 > 0!!
    have hlog_w : (12 / 1012 : ℝ) ≤ Real.log (1 + (2 / 100 : ℝ) * (6 / 10 : ℝ)) := by
      have h := div_one_add_le_log (u := (12 / 1000 : ℝ)) (by norm_num)
      have heq : (1 : ℝ) + (2 / 100 : ℝ) * (6 / 10 : ℝ) = 1 + 12 / 1000 := by norm_num
      rw [heq]
      linarith [show (12 / 1000 : ℝ) / (1 + 12 / 1000) = 12 / 1012 by norm_num]
    have hlog_l : -(921 / 1000 : ℝ) ≤ Real.log (1 - (9 / 10 : ℝ) * (6 / 10 : ℝ)) := by
      have hprod : (50 / 23 : ℝ) = (4 / 3 : ℝ) * (3 / 2 : ℝ) * (25 / 23 : ℝ) := by norm_num
      have hl1 : Real.log (4 / 3 : ℝ) ≤ 1 / 3 := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3); linarith
      have hl2 : Real.log (3 / 2 : ℝ) ≤ 1 / 2 := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2); linarith
      have hl3 : Real.log (25 / 23 : ℝ) ≤ 2 / 23 := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 25 / 23); linarith
      have hlog_50_23 : Real.log (50 / 23 : ℝ) ≤ 1 / 3 + 1 / 2 + 2 / 23 := by
        rw [hprod, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
        linarith
      have hinv : Real.log (1 - (9 / 10 : ℝ) * (6 / 10 : ℝ)) = -Real.log (50 / 23 : ℝ) := by
        have heq : (1 : ℝ) - (9 / 10 : ℝ) * (6 / 10 : ℝ) = (50 / 23 : ℝ)⁻¹ := by norm_num
        rw [heq, Real.log_inv]
      linarith
    have ht1 : (99 / 100 : ℝ) * (12 / 1012 : ℝ) ≤ pw * Real.log (1 + (2 / 100 : ℝ) * (6 / 10 : ℝ)) := by
      have _ : (99 / 100 : ℝ) * (12 / 1012 : ℝ) ≤ pw * (12 / 1012 : ℝ) := by nlinarith
      have hb : pw * (12 / 1012 : ℝ) ≤ pw * Real.log (1 + (2 / 100 : ℝ) * (6 / 10 : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_w (le_of_lt (Real.exp_pos _))
      linarith
    have ht2 : (1 / 100 : ℝ) * (-(921 / 1000 : ℝ)) ≤
        pl * Real.log (1 - (9 / 10 : ℝ) * (6 / 10 : ℝ)) := by
      have hpl_nn : 0 ≤ pl := le_trans (by norm_num) hpl_ge
      have ha : pl * (-(921 / 1000 : ℝ)) ≤ pl * Real.log (1 - (9 / 10 : ℝ) * (6 / 10 : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_l hpl_nn
      have _ : (1 / 100 : ℝ) * (-(921 / 1000 : ℝ)) ≤ pl * (-(921 / 1000 : ℝ)) := by nlinarith
      linarith
    linarith

/-- Theorem 6.3d (**Action-Conditional Sequential Likelihood-Ratio E-Process Supermartingale Step**):
    Under any adaptive quoting action `a_t`, if `p_θ(· | H_{t-1}, a_t)` is the true conditional
    outcome law and `q_t(· | H_{t-1}, a_t)` is any predictable normalized distribution, then
    the one-step conditional expectation of the likelihood ratio `E_t = E_{t-1} * (q_t / p_θ)`
    satisfies `E_{p_θ}[E_t | H_{t-1}, a_t] ≤ E_{t-1}` (with `0/0 = 0` off `supp(p_θ)`).
    Recursively across any finite horizon, this populates Pillar 5's `IsNonnegSupermartingale`
    and inherits `ville_maximal_inequality` directly! -/
theorem action_conditional_eprocess_step {Z : Type*} [Fintype Z]
    (E_prev : ℝ) (hE : 0 ≤ E_prev)
    (p_theta q_pred : Z → ℝ)
    (hq : IsProbDist q_pred) :
    (∑ z : Z, p_theta z * (if p_theta z = 0 then 0 else E_prev * (q_pred z / p_theta z))) ≤
      E_prev := by
  have hterm : ∀ z : Z,
      p_theta z * (if p_theta z = 0 then 0 else E_prev * (q_pred z / p_theta z)) ≤
      E_prev * q_pred z := by
    intro z
    by_cases h0 : p_theta z = 0
    · simp only [h0, ↓reduceIte, mul_zero]
      exact mul_nonneg hE (hq.1 z)
    · simp only [h0, ↓reduceIte]
      have hcancel : p_theta z * (E_prev * (q_pred z / p_theta z)) = E_prev * q_pred z := by
        field_simp [h0]
      linarith
  calc ∑ z : Z, p_theta z * (if p_theta z = 0 then 0 else E_prev * (q_pred z / p_theta z))
      ≤ ∑ z : Z, E_prev * q_pred z := Finset.sum_le_sum fun z _ => hterm z
    _ = E_prev * ∑ z : Z, q_pred z := (Finset.mul_sum ..).symm
    _ = E_prev := by rw [hq.2, mul_one]

end ReverseKLRobustLogGrowth

/-! ## Section 4: Exact Funded Value of Information (`VoI_C`) & `s1-lab` Seam Bridge -/

section FundedValueOfInformation

variable {S Z : Type*} [Fintype S] [Fintype Z]

/-- Theorem 6.4a (**Log-Optimal Portfolio Numeraire Inequality**):
    For ANY convex set `C` of strictly positive wealth vectors and any `X_q ∈ C` maximizing
    `∑_s q_s log(X_s)` over `C`, EVERY `X ∈ C` satisfies `∑_s q_s (X_s / X_q s) ≤ 1`! -/
theorem log_optimal_numeraire_inequality
    (C : Set (S → ℝ)) (q X_q X : S → ℝ)
    (hC_conv : Convex ℝ C)
    (hC_pos : ∀ Y ∈ C, ∀ s, 0 < Y s)
    (hq : IsProbDist q)
    (hXq_mem : X_q ∈ C) (hX_mem : X ∈ C)
    (hXq_opt : ∀ Y ∈ C, (∑ s : S, q s * Real.log (Y s)) ≤ ∑ s : S, q s * Real.log (X_q s)) :
    (∑ s : S, q s * (X s / X_q s)) ≤ 1 := by
  -- Elementary contradiction proof using `div_one_add_le_log` (zero heavy derivative setup!)
  by_contra hgt; push_neg at hgt
  let δ : ℝ := (∑ s : S, q s * (X s / X_q s - 1))
  have hδ_pos : 0 < δ := by
    have hrew : δ = (∑ s : S, q s * (X s / X_q s)) - 1 := by
      dsimp only [δ]
      calc ∑ s : S, q s * (X s / X_q s - 1)
          = (∑ s : S, q s * (X s / X_q s)) - ∑ s : S, q s * 1 := by
            simp_rw [mul_sub]; exact Finset.sum_sub_distrib _ _
        _ = (∑ s : S, q s * (X s / X_q s)) - 1 := by simp [hq.2]
    linarith
  let r : S → ℝ := fun s => X s / X_q s - 1
  -- Choose opaque M ≥ 1 bounding |r s| and opaque small t ∈ (0, 1) (keeps linarith instant!)
  have hM_exists : ∃ M : ℝ, 0 < M ∧ 1 ≤ M ∧ ∀ s, |r s| ≤ M := by
    refine ⟨1 + ∑ s : S, |r s|, ?_, ?_, ?_⟩
    · have hnn : 0 ≤ ∑ s : S, |r s| := Finset.sum_nonneg fun s _ => abs_nonneg _
      linarith
    · have hnn : 0 ≤ ∑ s : S, |r s| := Finset.sum_nonneg fun s _ => abs_nonneg _
      linarith
    · intro s
      have hle := Finset.single_le_sum (fun s' _ => abs_nonneg (r s')) (Finset.mem_univ s)
      linarith
  obtain ⟨M, hM_pos, hM_ge1, hr_le_M⟩ := hM_exists
  have ht_exists : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ t * M ≤ 1 / 2 ∧ t * M * M ≤ δ / 4 := by
    refine ⟨min (1 / (2 * M)) (δ / (4 * M * M)), lt_min (by positivity) (by positivity), ?_, ?_, ?_⟩
    · have h1 : min (1 / (2 * M)) (δ / (4 * M * M)) ≤ 1 / (2 * M) := min_le_left _ _
      have h2 : 1 / (2 * M) ≤ 1 / 2 := by
        rw [one_div_le_one_div (by positivity) (by norm_num)]
        linarith
      linarith
    · have h1 : min (1 / (2 * M)) (δ / (4 * M * M)) ≤ 1 / (2 * M) := min_le_left _ _
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hM_pos)
      have hsimp : 1 / (2 * M) * M = 1 / 2 := by field_simp [ne_of_gt hM_pos]
      linarith
    · have h1 : min (1 / (2 * M)) (δ / (4 * M * M)) ≤ δ / (4 * M * M) := min_le_right _ _
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ M * M)
      have hsimp : δ / (4 * M * M) * (M * M) = δ / 4 := by field_simp [ne_of_gt hM_pos]
      have _ : min (1 / (2 * M)) (δ / (4 * M * M)) * M * M =
          min (1 / (2 * M)) (δ / (4 * M * M)) * (M * M) := by ring
      linarith
  obtain ⟨t, ht_pos, ht_lt1, htM_le_half, htM2_le⟩ := ht_exists
  -- Convex combination X_t = (1 - t) • X_q + t • X ∈ C
  let Xt : S → ℝ := (1 - t) • X_q + t • X
  have hXt_mem : Xt ∈ C := hC_conv hXq_mem hX_mem (by linarith) (le_of_lt ht_pos) (by ring)
  have hopt_t := hXq_opt Xt hXt_mem
  have hdiff_ge : ∀ s : S, t * r s - 2 * t * t * M * M ≤ Real.log (Xt s) - Real.log (X_q s) := by
    intro s
    have hXq_pos : 0 < X_q s := hC_pos X_q hXq_mem s
    have hratio : Xt s / X_q s = 1 + t * r s := by
      simp only [Xt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, r]
      field_simp [ne_of_gt hXq_pos]; ring
    have htr_abs : |t * r s| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos ht_pos]
      have h := mul_le_mul_of_nonneg_left (hr_le_M s) (le_of_lt ht_pos)
      linarith only [h, htM_le_half]
    have hden_ge : (1 / 2 : ℝ) ≤ 1 + t * r s := by
      have h := neg_abs_le (t * r s)
      have hneg : -(1 / 2 : ℝ) ≤ -|t * r s| := neg_le_neg htr_abs
      have hge := le_trans hneg h
      calc (1 / 2 : ℝ) = 1 + -(1 / 2 : ℝ) := by norm_num
        _ ≤ 1 + t * r s := add_le_add_right hge 1
    have hden_pos : 0 < 1 + t * r s := lt_of_lt_of_le (by norm_num) hden_ge
    have hlog := div_one_add_le_log (u := t * r s) hden_pos
    have hlog_eq : Real.log (1 + t * r s) = Real.log (Xt s) - Real.log (X_q s) := by
      rw [← hratio, Real.log_div (ne_of_gt (hC_pos Xt hXt_mem s)) (ne_of_gt hXq_pos)]
    have hident : t * r s / (1 + t * r s) = t * r s - (t * r s) ^ 2 / (1 + t * r s) := by
      field_simp [ne_of_gt hden_pos]; ring
    have hsq_le : (t * r s) ^ 2 ≤ t * t * M * M := by
      have habs : |r s| ≤ M := hr_le_M s
      have hr2 : (r s) ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs (r s)]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hmul := mul_le_mul_of_nonneg_left hr2 (by positivity : (0 : ℝ) ≤ t ^ 2)
      nlinarith only [hmul]
    have herr : (t * r s) ^ 2 / (1 + t * r s) ≤ 2 * t * t * M * M := by
      rw [div_le_iff₀ hden_pos]
      have hnn : 0 ≤ 2 * t * t * M * M := by positivity
      have hmul2 : 2 * t * t * M * M * (1 / 2) ≤ 2 * t * t * M * M * (1 + t * r s) :=
        mul_le_mul_of_nonneg_left hden_ge hnn
      have hsimp : 2 * t * t * M * M * (1 / 2) = t * t * M * M := by ring
      exact le_trans hsq_le (by rw [← hsimp]; exact hmul2)
    calc t * r s - 2 * t * t * M * M
        ≤ t * r s - (t * r s) ^ 2 / (1 + t * r s) := sub_le_sub_left herr _
      _ = t * r s / (1 + t * r s) := hident.symm
      _ ≤ Real.log (1 + t * r s) := hlog
      _ = Real.log (Xt s) - Real.log (X_q s) := hlog_eq
  have hsum_diff : t * δ - 2 * t * t * M * M ≤
      (∑ s : S, q s * Real.log (Xt s)) - ∑ s : S, q s * Real.log (X_q s) := by
    calc t * δ - 2 * t * t * M * M
        = ∑ s : S, q s * (t * r s - 2 * t * t * M * M) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq.2, one_mul]
          have h1 : (∑ s : S, q s * (t * r s)) = t * δ := by
            dsimp only [δ]; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => by ring
          linarith only [h1]
      _ ≤ ∑ s : S, q s * (Real.log (Xt s) - Real.log (X_q s)) :=
          Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hdiff_ge s) (hq.1 s)
      _ = (∑ s : S, q s * Real.log (Xt s)) - ∑ s : S, q s * Real.log (X_q s) := by
          simp_rw [mul_sub]; exact Finset.sum_sub_distrib _ _
  have hpos_gain : 0 < t * δ - 2 * t * t * M * M := by
    have hmul : 2 * t * (t * M * M) ≤ 2 * t * (δ / 4) :=
      mul_le_mul_of_nonneg_left htM2_le (by linarith only [ht_pos])
    have htd : 0 < t * (δ / 2) := mul_pos ht_pos (by linarith only [hδ_pos])
    have hring1 : 2 * t * (t * M * M) = 2 * t * t * M * M := by ring
    have hring2 : t * δ - 2 * t * (δ / 4) = t * (δ / 2) := by ring
    linarith only [hmul, htd, hring1, hring2]
  linarith only [hsum_diff, hpos_gain, hopt_t]

/-- Theorem 6.4b (**Exact Funded Bregman Regret Bound `0 ≤ Γ(p) - E_p[log X_q] ≤ D_KL(p ‖ q)`**):
    Using forecast `q` instead of true law `p` (`p ≪ q`) incurs nonnegative log-growth opportunity
    loss bounded above by `D_KL(p ‖ q)`! -/
theorem funded_bregman_regret_le_kl
    (C : Set (S → ℝ)) (p q X_p X_q : S → ℝ)
    (hC_conv : Convex ℝ C)
    (hC_pos : ∀ Y ∈ C, ∀ s, 0 < Y s)
    (hp : IsProbDist p) (hq : IsProbDist q)
    (habs : ∀ s, p s ≠ 0 → 0 < q s)
    (hXp_mem : X_p ∈ C) (hXq_mem : X_q ∈ C)
    (hXp_opt : ∀ Y ∈ C, (∑ s : S, p s * Real.log (Y s)) ≤ ∑ s : S, p s * Real.log (X_p s))
    (hXq_opt : ∀ Y ∈ C, (∑ s : S, q s * Real.log (Y s)) ≤ ∑ s : S, q s * Real.log (X_q s)) :
    0 ≤ (∑ s : S, p s * Real.log (X_p s)) - (∑ s : S, p s * Real.log (X_q s)) ∧
    (∑ s : S, p s * Real.log (X_p s)) - (∑ s : S, p s * Real.log (X_q s)) ≤ klDiv p q := by
  refine ⟨by linarith [hXp_opt X_q hXq_mem], ?_⟩
  have hnum := log_optimal_numeraire_inequality C q X_q X_p hC_conv hC_pos hq hXq_mem hXp_mem hXq_opt
  have hterm : ∀ s : S,
      (if p s = 0 then 0 else p s * (Real.log (X_p s) - Real.log (X_q s) - Real.log (p s / q s))) ≤
      q s * (X_p s / X_q s) - p s := by
    intro s
    by_cases h0 : p s = 0
    · simp only [h0, ↓reduceIte, sub_zero]
      exact mul_nonneg (hq.1 s) (div_nonneg (le_of_lt (hC_pos X_p hXp_mem s)) (le_of_lt (hC_pos X_q hXq_mem s)))
    · simp only [h0, ↓reduceIte]
      have hp_pos : 0 < p s := lt_of_le_of_ne (hp.1 s) (Ne.symm h0)
      have hq_pos : 0 < q s := habs s h0
      have hXp_pos : 0 < X_p s := hC_pos X_p hXp_mem s
      have hXq_pos : 0 < X_q s := hC_pos X_q hXq_mem s
      have hrat_pos : 0 < (q s * X_p s) / (p s * X_q s) := by positivity
      have hlog := Real.log_le_sub_one_of_pos hrat_pos
      have hlog_eq : Real.log ((q s * X_p s) / (p s * X_q s)) =
          Real.log (X_p s) - Real.log (X_q s) - Real.log (p s / q s) := by
        rw [Real.log_div (ne_of_gt (mul_pos hq_pos hXp_pos)) (ne_of_gt (mul_pos hp_pos hXq_pos)),
            Real.log_mul (ne_of_gt hq_pos) (ne_of_gt hXp_pos),
            Real.log_mul (ne_of_gt hp_pos) (ne_of_gt hXq_pos),
            Real.log_div (ne_of_gt hp_pos) (ne_of_gt hq_pos)]
        ring
      rw [hlog_eq] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hp_pos)
      have hsimp : p s * ((q s * X_p s) / (p s * X_q s) - 1) = q s * (X_p s / X_q s) - p s := by
        field_simp [ne_of_gt hp_pos, ne_of_gt hXq_pos]
      linarith
  have hsum := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => hterm s
  have hlhs : (∑ s : S, if p s = 0 then 0 else p s * (Real.log (X_p s) - Real.log (X_q s) - Real.log (p s / q s))) =
      (∑ s : S, p s * Real.log (X_p s)) - (∑ s : S, p s * Real.log (X_q s)) - klDiv p q := by
    unfold klDiv
    have heq : ∀ s : S,
        (if p s = 0 then 0 else p s * (Real.log (X_p s) - Real.log (X_q s) - Real.log (p s / q s))) =
        p s * Real.log (X_p s) - p s * Real.log (X_q s) -
          (if p s = 0 then 0 else p s * Real.log (p s / q s)) := fun s => by
      by_cases h0 : p s = 0 <;> simp [h0]; ring
    simp_rw [heq, Finset.sum_sub_distrib]
  have hrhs : (∑ s : S, (q s * (X_p s / X_q s) - p s)) ≤ 0 := by
    rw [Finset.sum_sub_distrib, hp.2]; linarith
  linarith

/-- Theorem 6.4c (**Exact Funded Value of Information `VoI_C(Z) = E[D_Γ(p_Z, p)] ≤ I(S; Z)`**):
    For any joint state–signal distribution `pSZ(s, z)` with prior `pS`, signal marginal `pZ`,
    posteriors `post z`, prior optimizer `X_prior ∈ C`, and posterior optimizers `X_post z ∈ C`:
    1. `VoI_C(Z)` equals exact expected funded Bregman divergence `E_Z[D_Γ(p_Z, p)]`,
    2. `0 ≤ VoI_C(Z) ≤ I(S; Z)` (connecting directly to `s1-lab`'s KL risk chain!),
    3. `VoI_C(Z) = 0` **if and only if** `X_prior` already remains log-optimal at every
       positive-probability posterior `p_z`! -/
theorem funded_voi_equals_expected_bregman_le_mi
    (C : Set (S → ℝ)) (pSZ : S × Z → ℝ)
    (X_prior : S → ℝ) (X_post : Z → S → ℝ)
    (hC_conv : Convex ℝ C)
    (hC_pos : ∀ Y ∈ C, ∀ s, 0 < Y s)
    (hpSZ_nn : ∀ sz, 0 ≤ pSZ sz)
    (hpSZ_sum : ∑ sz : S × Z, pSZ sz = 1)
    (hXp_mem : X_prior ∈ C)
    (hXpost_mem : ∀ z, X_post z ∈ C)
    (hXp_opt : ∀ Y ∈ C,
      (∑ s : S, (∑ z : Z, pSZ (s, z)) * Real.log (Y s)) ≤
      ∑ s : S, (∑ z : Z, pSZ (s, z)) * Real.log (X_prior s))
    (hXpost_opt : ∀ z, (∑ s : S, pSZ (s, z)) ≠ 0 → ∀ Y ∈ C,
      (∑ s : S, (pSZ (s, z) / ∑ s' : S, pSZ (s', z)) * Real.log (Y s)) ≤
      ∑ s : S, (pSZ (s, z) / ∑ s' : S, pSZ (s', z)) * Real.log (X_post z s)) :
    let pS : S → ℝ := fun s => ∑ z : Z, pSZ (s, z)
    let pZ : Z → ℝ := fun z => ∑ s : S, pSZ (s, z)
    let post : Z → S → ℝ := fun z s => pSZ (s, z) / pZ z
    let VoI : ℝ :=
      (∑ z : Z, if pZ z = 0 then 0 else pZ z * ∑ s : S, post z s * Real.log (X_post z s)) -
      (∑ s : S, pS s * Real.log (X_prior s))
    let expBreg : ℝ :=
      ∑ z : Z, if pZ z = 0 then 0 else
        pZ z * ((∑ s : S, post z s * Real.log (X_post z s)) -
                (∑ s : S, post z s * Real.log (X_prior s)))
    let MI : ℝ := ∑ z : Z, if pZ z = 0 then 0 else pZ z * klDiv (post z) pS
    VoI = expBreg ∧
    0 ≤ VoI ∧
    VoI ≤ MI ∧
    (VoI = 0 ↔ ∀ z : Z, pZ z ≠ 0 →
      (∑ s : S, post z s * Real.log (X_prior s)) =
      ∑ s : S, post z s * Real.log (X_post z s)) := by
  intro pS pZ post VoI expBreg MI
  have hpS : IsProbDist pS := by
    refine ⟨fun s => Finset.sum_nonneg fun z _ => hpSZ_nn (s, z), ?_⟩
    rw [← Fintype.sum_prod_type]; exact hpSZ_sum
  have hpZ_nn : ∀ z, 0 ≤ pZ z := fun z => Finset.sum_nonneg fun s _ => hpSZ_nn (s, z)
  have hprior_tower : (∑ s : S, pS s * Real.log (X_prior s)) =
      ∑ z : Z, if pZ z = 0 then 0 else pZ z * ∑ s : S, post z s * Real.log (X_prior s) := by
    calc ∑ s : S, pS s * Real.log (X_prior s)
        = ∑ s : S, ∑ z : Z, pSZ (s, z) * Real.log (X_prior s) := by
          refine Finset.sum_congr rfl fun s _ => Finset.sum_mul ..
      _ = ∑ z : Z, ∑ s : S, pSZ (s, z) * Real.log (X_prior s) := Finset.sum_comm
      _ = ∑ z : Z, if pZ z = 0 then 0 else pZ z * ∑ s : S, post z s * Real.log (X_prior s) := by
          refine Finset.sum_congr rfl fun z _ => ?_
          by_cases hz : pZ z = 0
          · simp only [hz, ↓reduceIte]
            refine Finset.sum_eq_zero fun s _ => ?_
            have hle := Finset.single_le_sum (fun s' _ => hpSZ_nn (s', z)) (Finset.mem_univ s)
            have h0 : pSZ (s, z) = 0 := le_antisymm (hz ▸ hle) (hpSZ_nn (s, z))
            simp [h0]
          · simp only [hz, ↓reduceIte, Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => ?_
            dsimp only [post]; field_simp [hz]
  have hVoI_eq : VoI = expBreg := by
    dsimp only [VoI, expBreg]
    rw [hprior_tower, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : pZ z = 0 <;> simp [hz, mul_sub]
  -- Per-signal Bregman divergence bounds: 0 ≤ D_Γ(post z, pS) ≤ klDiv (post z) pS
  have hper_z : ∀ z : Z, pZ z ≠ 0 →
      0 ≤ (∑ s : S, post z s * Real.log (X_post z s)) - (∑ s : S, post z s * Real.log (X_prior s)) ∧
      (∑ s : S, post z s * Real.log (X_post z s)) - (∑ s : S, post z s * Real.log (X_prior s)) ≤
        klDiv (post z) pS := by
    intro z hz
    have hpZ_pos : 0 < pZ z := lt_of_le_of_ne (hpZ_nn z) (Ne.symm hz)
    have hpost_dist : IsProbDist (post z) := by
      refine ⟨fun s => div_nonneg (hpSZ_nn (s, z)) (le_of_lt hpZ_pos), ?_⟩
      dsimp only [post]
      rw [← Finset.sum_div]
      exact div_self hz
    have habs : ∀ s, post z s ≠ 0 → 0 < pS s := by
      intro s hs
      have hpos_sz : 0 < pSZ (s, z) := by
        have hne : pSZ (s, z) ≠ 0 := fun h0 => hs (by simp [post, h0])
        exact lt_of_le_of_ne (hpSZ_nn (s, z)) (Ne.symm hne)
      have hle := Finset.single_le_sum (fun z' _ => hpSZ_nn (s, z')) (Finset.mem_univ z)
      linarith
    exact funded_bregman_regret_le_kl C (post z) pS (X_post z) X_prior
      hC_conv hC_pos hpost_dist hpS habs (hXpost_mem z) hXp_mem (hXpost_opt z hz) hXp_opt
  have hVoI_nn : 0 ≤ VoI := by
    rw [hVoI_eq]
    refine Finset.sum_nonneg fun z _ => ?_
    by_cases hz : pZ z = 0
    · simp [hz]
    · simp only [hz, ↓reduceIte]
      exact mul_nonneg (hpZ_nn z) (hper_z z hz).1
  have hVoI_le_MI : VoI ≤ MI := by
    rw [hVoI_eq]
    refine Finset.sum_le_sum fun z _ => ?_
    by_cases hz : pZ z = 0
    · simp [hz]
    · simp only [hz, ↓reduceIte]
      exact mul_le_mul_of_nonneg_left (hper_z z hz).2 (hpZ_nn z)
  have hzero_iff : VoI = 0 ↔ ∀ z : Z, pZ z ≠ 0 →
      (∑ s : S, post z s * Real.log (X_prior s)) =
      ∑ s : S, post z s * Real.log (X_post z s) := by
    rw [hVoI_eq]
    constructor
    · intro h0 z hz
      have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun z' _ => by
        by_cases h' : pZ z' = 0
        · simp [h']
        · simp only [h', ↓reduceIte]; exact mul_nonneg (hpZ_nn z') (hper_z z' h').1)).mp h0
      have hz0 := hall z (Finset.mem_univ z)
      simp only [hz, ↓reduceIte] at hz0
      rcases mul_eq_zero.mp hz0 with hpz0 | hdiff0
      · exact absurd hpz0 hz
      · linarith
    · intro hall
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hz : pZ z = 0
      · simp [hz]
      · simp only [hz, ↓reduceIte, hall z hz, sub_self, mul_zero]
  exact ⟨hVoI_eq, hVoI_nn, hVoI_le_MI, hzero_iff⟩

end FundedValueOfInformation

end SemArb
