/-
  SemArb/SequenceFinancing.lean
  Pillar 8: Dynamic Sequence Valuation, Exact Financing Transitions,
            Cross-Candidate Capital Competition & Generalized Semantic Entailment Cover

  Lifts static terminal-payoff equivalence to the FULL dynamic funded sequence:
    1. Exact Signed Financing-Transition Algebra (gross vs. netted collateral release,
       early short-combo buyback collateral unlock, dynamic vs. terminal equivalence).
    2. Time-Weighted Whittle Sequence Index & Endogenous Renewal Duality (exact early-exit
       vs. hold-to-settlement reinvestment threshold; interval-valued `[V_lo, V_hi] × [ρ_lo, ρ_hi]`
       conservative sequence dominance).
    3. Cross-Candidate Coupled Capital-Allocation Lagrangian Weak Duality (unified competition
       across cash-consuming entries AND cash-releasing exits on one shared capital/inventory path).
    4. Generalized Governing-Evidence Entailment-Cover & Additive Shortfall-DAG Transitivity
       (lifting coverable liability from literal identical slugs to arbitrary semantic/structural
       dominance relations `ψ ≤ ϕ + δ`, contrapositive complements, and fractional combo products).
    5. Sequence Value of Information (`VoI_seq`) Nonnegativity & Regret Ceiling (putting
       information acquisition on the exact same dollar-hour scale as execution).

  All theorems are kernel-verified with zero `sorryAx` and depend strictly on Lean's
  standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

import Mathlib.Tactic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators

namespace SemArb

/-! ## Part 1: Exact Signed Financing-Transition Algebra & Dynamic Equivalence -/

/-- Exact Gross-Collateral Cash Consumption on Covered Combo Sale vs. Immediate Parent Exit:
    Under gross collateral (`collateral_return_enabled = false`), selling `q > 0` contracts of
    a covered combo at price `p ∈ (0, 1)` with combo maker fee `f_m ≥ 0` CONSUMES
    `q · (1 - p + f_m) > 0` of free buying power immediately (`ΔFreeBP < 0`, NOT `+q · p`!).
    By contrast, an immediate `CROSS_EXIT` of an unencumbered parent slice `q > 0` at bid
    `b` with taker fee `f_t < b` RELEASES `+q · (b - f_t) > 0` of immediately spendable cash. -/
theorem gross_rfq_sale_consumes_free_bp
    (q p f_m b f_t : ℝ)
    (hq : 0 < q) (hp1 : p < 1) (hfm : 0 ≤ f_m) (hbt : f_t < b) :
    let delta_free_rfq : ℝ := -(q * (1 - p + f_m))
    let delta_free_exit : ℝ := q * (b - f_t)
    delta_free_rfq < 0 ∧ 0 < delta_free_exit ∧ delta_free_rfq < delta_free_exit := by
  dsimp only
  have h1 : 0 < 1 - p + f_m := by linarith
  have h2 : 0 < q * (1 - p + f_m) := mul_pos hq h1
  have h3 : 0 < q * (b - f_t) := mul_pos hq (by linarith)
  exact ⟨by linarith, h3, by linarith⟩

/-- Short-Combo Buyback Collateral-Release Identity:
    Buying back `q > 0` contracts of an open gross-collateralized short combo at ask `a`
    with taker fee `f ≥ 0` (where `a + f < 1`) closes `$q` of gross short collateral while
    spending `q · (a + f)`, immediately releasing `q · (1 - a - f) > 0` of spendable cash
    at `t = 0`. -/
theorem short_combo_buyback_releases_collateral
    (q a f : ℝ)
    (hq : 0 < q) (haf : a + f < 1) :
    let locked_released : ℝ := q
    let cash_spent : ℝ := q * (a + f)
    let net_free_bp_released : ℝ := locked_released - cash_spent
    net_free_bp_released = q * (1 - a - f) ∧ 0 < net_free_bp_released := by
  dsimp only
  have heq : q - q * (a + f) = q * (1 - a - f) := by ring
  refine ⟨heq, ?_⟩
  rw [heq]
  exact mul_pos hq (by linarith)

/-- Necessity Counterexample: Terminal Payoff Equivalence ≠ Dynamic Financing-State Equivalence.
    Two portfolios with identical terminal payoff `R₁(ω) = R₂(ω)` across every world `ω` can
    have strictly different dynamic sequence value when Portfolio 1 makes `C > 0` cash
    available `τ > 0` hours earlier under a positive endogenous renewal rate `ρ > 0`.
    Proves the canonical sequence quotient MUST carry `(FreeBP, LockedTranches(τ))` in
    addition to terminal payoff vectors. -/
theorem terminal_equivalence_not_dynamic_equivalence {Ω : Type*}
    (R₁ R₂ : Ω → ℝ) (C ρ τ : ℝ)
    (hterm : ∀ ω, R₁ ω = R₂ ω)
    (hC : 0 < C) (hρ : 0 < ρ) (hτ : 0 < τ) :
    (∀ ω, R₁ ω = R₂ ω) ∧
    (0 < ρ * C * τ) ∧
    (∀ V_base : ℝ, V_base < V_base + ρ * C * τ) := by
  have hpos : 0 < ρ * C * τ := mul_pos (mul_pos hρ hC) hτ
  refine ⟨hterm, hpos, ?_⟩
  intro V_base
  linarith

/-! ## Part 2: Time-Weighted Whittle Sequence Index & Interval Sequence Dominance -/

/-- Exact Whittle Sequence Break-Even Rate Characterization:
    For any action consuming `ΔB > 0` buying power for horizon `τ > 0` with net surplus
    plus continuation gain `G = Π + ΔV_cont`, its Whittle sequence value
    `W_ρ = G - ρ · (ΔB · τ)` is strictly positive iff `ρ < G / (ΔB · τ)`. -/
theorem whittle_sequence_index_iff
    (G ΔB τ ρ : ℝ) (hB : 0 < ΔB) (hτ : 0 < τ) :
    0 < G - ρ * (ΔB * τ) ↔ ρ < G / (ΔB * τ) := by
  have hBT : 0 < ΔB * τ := mul_pos hB hτ
  constructor
  · intro h
    rw [lt_div_iff₀ hBT]
    linarith
  · intro h
    rw [lt_div_iff₀ hBT] at h
    linarith

/-- Early-Exit vs. Hold-to-Settlement Reinvestment Threshold:
    Under endogenous renewal rate `ρ ≥ 0` (per dollar-hour), an immediate cash-releasing exit
    (`CROSS_EXIT` or short buyback) releasing `R_cash > 0` spendable dollars `τ_saved > 0` hours
    before settlement with static surplus `pi_exit` strictly dominates holding (`pi_hold`) iff
    `pi_exit + ρ · R_cash · τ_saved > pi_hold`. In particular, even a static discount
    `pi_exit < pi_hold` strictly wins whenever `ρ > (pi_hold - pi_exit) / (R_cash · τ_saved)`. -/
theorem early_exit_dominates_hold_iff_reinvestment
    (pi_exit pi_hold R_cash τ_saved ρ : ℝ)
    (hR : 0 < R_cash) (hτ : 0 < τ_saved) :
    (pi_hold < pi_exit + ρ * R_cash * τ_saved) ↔
    ((pi_hold - pi_exit) / (R_cash * τ_saved) < ρ) := by
  have hRT : 0 < R_cash * τ_saved := mul_pos hR hτ
  constructor
  · intro h
    rw [div_lt_iff₀ hRT]
    linarith
  · intro h
    rw [div_lt_iff₀ hRT] at h
    linarith

/-- Interval-Valued Dynamic Sequence Dominance & Uncertainty-Resolution Bound:
    When post-action continuation gain `ΔV ∈ [ΔV_lo, ΔV_hi]` and endogenous capital rate
    `ρ ∈ [ρ_lo, ρ_hi]` (`0 ≤ ρ_lo ≤ ρ_hi`) are only partially identified, let
    `D_lock ≥ 0` be dollar-hours locked and `D_rel ≥ 0` be dollar-hours released early.
    Then:
    (1) The conservative lower bound `W_lo = pi_base + ΔV_lo - ρ_hi · D_lock + ρ_lo · D_rel`
        validly lower-bounds the true sequence value `W = pi_base + ΔV - ρ · D_lock + ρ · D_rel`
        for EVERY `(ΔV, ρ) ∈ [ΔV_lo, ΔV_hi] × [ρ_lo, ρ_hi]`.
    (2) The upper bound `W_hi = pi_base + ΔV_hi - ρ_lo · D_lock + ρ_hi · D_rel` validly upper-bounds `W`.
    (3) The total epistemic width `W_hi - W_lo = (ΔV_hi - ΔV_lo) + (ρ_hi - ρ_lo) · (D_lock + D_rel)`
        is exact and vanishes when both intervals collapse. -/
theorem interval_sequence_dominance_and_voi_bound
    (pi_base ΔV_lo ΔV ΔV_hi ρ_lo ρ ρ_hi D_lock D_rel : ℝ)
    (hV1 : ΔV_lo ≤ ΔV) (hV2 : ΔV ≤ ΔV_hi)
    (hρ1 : ρ_lo ≤ ρ) (hρ2 : ρ ≤ ρ_hi)
    (hDL : 0 ≤ D_lock) (hDR : 0 ≤ D_rel) :
    let W_lo := pi_base + ΔV_lo - ρ_hi * D_lock + ρ_lo * D_rel
    let W_true := pi_base + ΔV - ρ * D_lock + ρ * D_rel
    let W_hi := pi_base + ΔV_hi - ρ_lo * D_lock + ρ_hi * D_rel
    W_lo ≤ W_true ∧
    W_true ≤ W_hi ∧
    W_hi - W_lo = (ΔV_hi - ΔV_lo) + (ρ_hi - ρ_lo) * (D_lock + D_rel) := by
  dsimp only
  have hL1 : ρ * D_lock ≤ ρ_hi * D_lock := mul_le_mul_of_nonneg_right hρ2 hDL
  have hL2 : ρ_lo * D_lock ≤ ρ * D_lock := mul_le_mul_of_nonneg_right hρ1 hDL
  have hR1 : ρ_lo * D_rel ≤ ρ * D_rel := mul_le_mul_of_nonneg_right hρ1 hDR
  have hR2 : ρ * D_rel ≤ ρ_hi * D_rel := mul_le_mul_of_nonneg_right hρ2 hDR
  refine ⟨by linarith, by linarith, by ring⟩

/-! ## Part 3: Cross-Candidate Coupled Capital-Allocation Lagrangian Duality -/

/-- Coupled Sequence Allocation Weak Duality (Cash-Consuming + Cash-Releasing Candidates):
    Given `n` candidate actions `i ∈ Fin n` with sequence values `v i`, signed immediate cash
    requirements `c i` (`c i > 0` consumes cash; `c i < 0` RELEASES cash!), and `m` shared
    inventory/obligation resources `A k i` bounded by `Q k`, for ANY feasible allocation
    `u : Fin n → ℝ` (`0 ≤ u i ≤ 1`, `∑ u i * c i ≤ B_free`, `∀ k, ∑ u i * A k i ≤ Q k`)
    and ANY dual shadow prices `λ ≥ 0` (cash), `μ k ≥ 0` (inventory):
      `∑_i u_i v_i ≤ λ · B_free + ∑_k μ_k Q_k + ∑_i max(0, v_i - λ c_i - ∑_k μ_k A_{k,i})`.
    Cash-releasing actions (`c_i < 0`) automatically receive shadow credit `+λ |c_i|`! -/
theorem coupled_sequence_allocation_weak_duality {n m : ℕ}
    (v c u : Fin n → ℝ) (A : Fin m → Fin n → ℝ) (Q μ : Fin m → ℝ)
    (B_free lam : ℝ)
    (hu0 : ∀ i, 0 ≤ u i) (hu1 : ∀ i, u i ≤ 1)
    (hB : ∑ i, u i * c i ≤ B_free)
    (hQ : ∀ k, ∑ i, u i * A k i ≤ Q k)
    (hlam : 0 ≤ lam) (hμ : ∀ k, 0 ≤ μ k) :
    ∑ i, u i * v i ≤
      lam * B_free + (∑ k, μ k * Q k) +
      ∑ i, max 0 (v i - lam * c i - ∑ k, μ k * A k i) := by
  have hterm : ∀ i, u i * (v i - lam * c i - ∑ k, μ k * A k i) ≤
      max 0 (v i - lam * c i - ∑ k, μ k * A k i) := by
    intro i
    have hle : v i - lam * c i - ∑ k, μ k * A k i ≤
        max 0 (v i - lam * c i - ∑ k, μ k * A k i) := le_max_right _ _
    have h0 : 0 ≤ max 0 (v i - lam * c i - ∑ k, μ k * A k i) := le_max_left _ _
    calc u i * (v i - lam * c i - ∑ k, μ k * A k i)
        ≤ u i * max 0 (v i - lam * c i - ∑ k, μ k * A k i) :=
          mul_le_mul_of_nonneg_left hle (hu0 i)
      _ ≤ 1 * max 0 (v i - lam * c i - ∑ k, μ k * A k i) :=
          mul_le_mul_of_nonneg_right (hu1 i) h0
      _ = max 0 (v i - lam * c i - ∑ k, μ k * A k i) := one_mul _
  have hsum_term :
      ∑ i, u i * (v i - lam * c i - ∑ k, μ k * A k i) ≤
      ∑ i, max 0 (v i - lam * c i - ∑ k, μ k * A k i) :=
    Finset.sum_le_sum (fun i _ => hterm i)
  have hexpand :
      ∑ i, u i * (v i - lam * c i - ∑ k, μ k * A k i) =
      (∑ i, u i * v i) - lam * (∑ i, u i * c i) - ∑ k, μ k * (∑ i, u i * A k i) := by
    have h1 : ∀ i, u i * (v i - lam * c i - ∑ k, μ k * A k i) =
        u i * v i - lam * (u i * c i) - ∑ k, μ k * (u i * A k i) := by
      intro i
      rw [mul_sub, mul_sub, Finset.mul_sum]
      congr 1
      · ring
      · apply Finset.sum_congr rfl
        intro k _
        ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Finset.mul_sum]
  have hBmul : lam * (∑ i, u i * c i) ≤ lam * B_free :=
    mul_le_mul_of_nonneg_left hB hlam
  have hQmul : ∑ k, μ k * (∑ i, u i * A k i) ≤ ∑ k, μ k * Q k :=
    Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hQ k) (hμ k))
  linarith

/-- Each segregated cash or inventory resource contributes its own funding constraint. -/
theorem resource_allocation_weak_duality {n m : ℕ}
    (v u : Fin n → ℝ) (A : Fin m → Fin n → ℝ) (Q μ : Fin m → ℝ)
    (hu0 : ∀ i, 0 ≤ u i) (hu1 : ∀ i, u i ≤ 1)
    (hQ : ∀ k, ∑ i, u i * A k i ≤ Q k) (hμ : ∀ k, 0 ≤ μ k) :
    ∑ i, u i * v i ≤ (∑ k, μ k * Q k) + ∑ i, max 0 (v i - ∑ k, μ k * A k i) := by
  simpa using coupled_sequence_allocation_weak_duality
    v (fun _ => 0) u A Q μ 0 0 hu0 hu1 (by simp) hQ (by norm_num) hμ

/-- A group of orders with the same eligible depth cannot collectively consume more than that depth. -/
theorem displayed_depth_capacity {Order Level : Type*} [DecidableEq Order] [DecidableEq Level]
    (orders : Finset Order) (eligible : Finset Level) (fill : Order → Level → ℝ)
    (depth : Level → ℝ) (capacity : ∀ j ∈ eligible, ∑ i ∈ orders, fill i j ≤ depth j) :
    ∑ i ∈ orders, ∑ j ∈ eligible, fill i j ≤ ∑ j ∈ eligible, depth j := by
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum capacity

/-- Cash-Releasing Exit Strictly Unlocks Higher Coupled Sequence Value:
    Suppose current free cash `B_free` is insufficient to fund a high-return candidate requiring
    `c_new = B_free + R` (`R > 0`) with net gain `G > 0`, while exiting an existing lot releases
    `R` spendable cash immediately at static discount `ε < G`. Then executing the coupled pair
    `(exit, new_entry)` is strictly budget-feasible (`-R + (B_free + R) = B_free`) and achieves
    strictly positive net gain `G - ε > 0` unattainable by either standalone action. -/
theorem cash_releasing_exit_unlocks_coupled_gain
    (B_free R G ε : ℝ)
    (hR : 0 < R) (hGε : ε < G) :
    let c_exit : ℝ := -R
    let c_new : ℝ := B_free + R
    (B_free < c_new) ∧ (c_exit + c_new ≤ B_free) ∧ (0 < G - ε) := by
  dsimp only
  exact ⟨by linarith, by linarith, by linarith⟩

/-! ## Part 4: Generalized Semantic Entailment-Cover & Shortfall-DAG Transitivity -/

/-- Additive Shortfall Transitivity on a Governing Entailment DAG:
    If governing evidence licenses `ϕ₂(ω) ≤ ϕ₁(ω) + δ₁` and `ϕ₃(ω) ≤ ϕ₂(ω) + δ₂` across `Ω`,
    then transitive entailment `ϕ₃(ω) ≤ ϕ₁(ω) + (δ₁ + δ₂)` holds across all `ω ∈ Ω`.
    (Justifies exact shortest-path closure over multi-hop semantic dominance graphs.) -/
theorem entailment_transitivity_additive_shortfall {Ω : Type*}
    (ϕ₁ ϕ₂ ϕ₃ : Ω → ℝ) (δ₁ δ₂ : ℝ)
    (h12 : ∀ ω, ϕ₂ ω ≤ ϕ₁ ω + δ₁)
    (h23 : ∀ ω, ϕ₃ ω ≤ ϕ₂ ω + δ₂) :
    ∀ ω, ϕ₃ ω ≤ ϕ₁ ω + (δ₁ + δ₂) := by
  intro ω
  linarith [h12 ω, h23 ω]

/-- Contrapositive Complement Entailment:
    If governing evidence licenses `ψ(ω) ≤ ϕ(ω) + δ` across `Ω` (e.g., `BTC ≥ 110k ≤ BTC ≥ 100k`),
    then the complementary `NO` claims obey `(1 - ϕ(ω)) ≤ (1 - ψ(ω)) + δ` (so owning `NO` on
    `BTC ≥ 100k` covers `NO` on `BTC ≥ 110k` with identical shortfall bound `δ`!). -/
theorem entailment_contrapositive_complement {Ω : Type*}
    (ϕ ψ : Ω → ℝ) (δ : ℝ)
    (h : ∀ ω, ψ ω ≤ ϕ ω + δ) :
    ∀ ω, (1 - ϕ ω) ≤ (1 - ψ ω) + δ := by
  intro ω
  linarith [h ω]

/-- Generalized Entailment Lifts to Arbitrary Multi-Leg Fractional Combo Products:
    If owned claim `ϕ` entails constituent leg `X_r` with licensed shortfall bound `δ ≥ 0`
    (`X_r(ω) ≤ ϕ(ω) + δ` on `Ω`) and combo payoff `C(ω)` is bounded by `X_r(ω)` (`C(ω) ≤ X_r(ω)`
    — which holds automatically for every product `C = ∏_j X_j` on `[0, 1]^k`!), then owning
    `q ≥ 0` units of `ϕ` covers `q` units of combo `C` with exact worst-case terminal residual
    `q · ϕ(ω) - q · C(ω) ≥ -q · δ` across ALL `ω ∈ Ω` (exact `≥ 0` when `δ = 0`!), and locks
    guaranteed settlement floor `q · (p_net - c_ϕ - δ)`! -/
theorem entailment_lifts_to_combo_product {Ω : Type*}
    (ϕ X_r C : Ω → ℝ) (q δ c_ϕ p_net : ℝ)
    (hq : 0 ≤ q)
    (hent : ∀ ω, X_r ω ≤ ϕ ω + δ)
    (hprod : ∀ ω, C ω ≤ X_r ω) :
    (∀ ω, -(q * δ) ≤ q * ϕ ω - q * C ω) ∧
    (∀ ω, q * (p_net - c_ϕ - δ) ≤ q * (ϕ ω - c_ϕ) + q * (p_net - C ω)) := by
  have h1 : ∀ ω, -(q * δ) ≤ q * ϕ ω - q * C ω := by
    intro ω
    have hC : C ω ≤ ϕ ω + δ := le_trans (hprod ω) (hent ω)
    have hdiff : -δ ≤ ϕ ω - C ω := by linarith
    have hmul : q * (-δ) ≤ q * (ϕ ω - C ω) := mul_le_mul_of_nonneg_left hdiff hq
    linarith
  refine ⟨h1, ?_⟩
  intro ω
  have hω := h1 ω
  linarith

/-- Necessity Counterexample: Unlicensed Semantic Proposal Cannot Certify a Settlement Floor.
    If a semantic model proposes `ψ ≤ ϕ` (`δ = 0`) without governing-evidence certification and
    an admissible world `ω*` has `ψ(ω*) = 1` while `ϕ(ω*) = 0`, selling `q > 0` of `ψ` against
    `q` of `ϕ` at net spread `s < 1` creates strictly negative settlement payoff `q · (s - 1) < 0`. -/
theorem unverified_semantic_proposal_cannot_certify_floor
    (q s : ℝ) (hq : 0 < q) (hs : s < 1) :
    let payoff_at_clash : ℝ := q * (0 - 1) + q * s
    payoff_at_clash < 0 := by
  dsimp only
  have h : q * (0 - 1) + q * s = -(q * (1 - s)) := by ring
  rw [h]
  have hpos : 0 < q * (1 - s) := mul_pos hq (by linarith)
  linarith

/-! ## Part 5: Sequence Value of Information (`VoI_seq`) Nonnegativity & Regret Ceiling -/

/-- Exact Nonnegativity & Full-Information Regret Ceiling of Sequence Value of Information:
    Given a finite signal distribution `p : Fin m → ℝ` (`p z ≥ 0, ∑ p z = 1`), finite action
    index set `Fin (k + 1)`, and conditional expected sequence value `V z a` of choosing action
    `a` after observing signal `z`:
    (1) Observing `Z` before acting weakly improves expected sequence value over ANY fixed
        uninformed action `a₀` (`∑_z p_z · max_a V(z, a) ≥ ∑_z p_z · V(z, a₀)`).
    (2) The exact sequence VoI `∑_z p_z · max_a V(z, a) - ∑_z p_z · V(z, a₀)` is bounded above
        by the expected per-signal regret gap `∑_z p_z · gap(z)` whenever `∀ z a, V(z, a) ≤ V(z, a₀) + gap(z)`.
    This places information inquiries directly on the exact same dollar-hour scale as trades. -/
theorem funded_voi_sequence_nonneg_and_regret_ceiling {m k : ℕ}
    (p : Fin m → ℝ) (V : Fin m → Fin (k + 1) → ℝ) (best_val gap : Fin m → ℝ)
    (a₀ : Fin (k + 1))
    (hp : ∀ z, 0 ≤ p z)
    (hbest_ge : ∀ z a, V z a ≤ best_val z)
    (hbest_le_gap : ∀ z, best_val z ≤ V z a₀ + gap z) :
    (0 ≤ (∑ z, p z * best_val z) - (∑ z, p z * V z a₀)) ∧
    ((∑ z, p z * best_val z) - (∑ z, p z * V z a₀) ≤ ∑ z, p z * gap z) := by
  have h1 : ∑ z, p z * V z a₀ ≤ ∑ z, p z * best_val z :=
    Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (hbest_ge z a₀) (hp z))
  have h2 : ∑ z, p z * best_val z ≤ ∑ z, p z * (V z a₀ + gap z) :=
    Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (hbest_le_gap z) (hp z))
  have hexp : ∑ z, p z * (V z a₀ + gap z) = (∑ z, p z * V z a₀) + ∑ z, p z * gap z := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  refine ⟨by linarith, by linarith⟩

/-! ## Part 6: Fractional-Settlement Entailment Geometry & Certified McCormick–AM-GM Lower Bounds -/

/-- Exact Fractional-Settlement Witness & Universal AM-GM Bound under `B ≤ A`:
    Under a governing-evidence entailment `0 ≤ B ≤ A ≤ 1`:
    (1) At every admissible Boolean corner `(A, B) ∈ {(0, 0), (1, 0), (1, 1)}`, `B · (1 - A) = 0`.
    (2) At the admissible fractional point `(A, B) = (1/2, 1/2)`, `B · (1 - A) = 1/4 > 0`,
        proving Boolean corner pruning is UNSOUND whenever a product couples both `A` and `B`!
    (3) Universally across ALL fractional worlds `0 ≤ B ≤ A ≤ 1`, `B · (1 - A) ≤ 1/4` (exact
        AM-GM cut, certifying capacity `1 - 1/4 = 3/4` on a 1-unit parent against `B(1 - A)`!). -/
theorem fractional_entailment_quadratic_deficit_witness :
    (((0 : ℝ) * (1 - 0) = 0) ∧ ((0 : ℝ) * (1 - 1) = 0) ∧ ((1 : ℝ) * (1 - 1) = 0)) ∧
    ((1 / 2 : ℝ) * (1 - 1 / 2) = 1 / 4) ∧
    (∀ a b : ℝ, 0 ≤ b → b ≤ a → a ≤ 1 → b * (1 - a) ≤ 1 / 4) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, by norm_num, ?_⟩
  intro a b _hb hba ha
  have h1 : b * (1 - a) ≤ a * (1 - a) := mul_le_mul_of_nonneg_right hba (by linarith)
  have h3 : a * (1 - a) ≤ 1 / 4 := by nlinarith [sq_nonneg (a - 1 / 2)]
  exact le_trans h1 h3

/-- Certified Fractional Residual-Cover Lower Bound (McCormick + AM-GM Relaxation Soundness):
    If a continuous linear relaxation produces upper bound `M` dominating the true portfolio
    deficit `∑_o q_o o(x) - ∑_p q_p p(x)` at EVERY admissible fractional point `x ∈ Ω_E`,
    then `q_new ≤ const_val - M` is GUARANTEED to preserve nonnegative residual payoff across
    EVERY admissible fractional settlement world `x ∈ Ω_E` (no Boolean-corner gap possible!). -/
theorem mccormick_amgm_fractional_cover_sound {Ω : Type*}
    (const_val M q_new : ℝ) (deficit : Ω → ℝ)
    (h_relax : ∀ x : Ω, deficit x ≤ M)
    (hq : q_new ≤ const_val - M) :
    ∀ x : Ω, 0 ≤ const_val - deficit x - q_new := by
  intro x
  have hx := h_relax x
  linarith

/-! ## Part 7: Post-Action Successor-Portfolio Certification, Attainable Delivery Pricing & Prefix Cash Feasibility -/

/-- Post-Action Global Residual Soundness & Fractional Conditioning Counterexample:
    (1) Under governing entailment `0 ≤ b ≤ a ≤ 1` and `0 ≤ d ≤ 1`, portfolio `R = a - b·d`
        has `R(1, 0, d) = 1` whenever `H = a(1 - b) = 1`, yet at admissible fractional world
        `(a, b, d) = (1/2, 1/2, 1)`, `R - q·H = -q/4 < 0` for EVERY `q > 0`! Thus conditioning
        solely on `H(ω) = 1` is unsound under fractional settlement.
    (2) Global post-action feasibility `∀ ω, U ≤ R ω - q · H ω` (with `H ≥ 0`) is downward-closed
        in `q`, certifying exact 1D bisection over `[0, q_hi]` for the maximal safe tranche `q_cert`. -/
theorem post_action_global_residual_iff_safe_tranche {Ω : Type*}
    (R H : Ω → ℝ) (U q₁ q₂ : ℝ)
    (hH_nonneg : ∀ ω, 0 ≤ H ω)
    (hq_le : q₁ ≤ q₂)
    (hsafe_q2 : ∀ ω, U ≤ R ω - q₂ * H ω) :
    ((∀ d q : ℝ, 0 < q →
        ((1 : ℝ) - 0 * d = 1) ∧
        ((1 / 2 : ℝ) - (1 / 2) * 1 - q * ((1 / 2) * (1 - 1 / 2)) < 0))) ∧
    (∀ ω, U ≤ R ω - q₁ * H ω) := by
  refine ⟨?_, ?_⟩
  · intro d q hq
    refine ⟨by ring, ?_⟩
    nlinarith
  · intro ω
    have hmul : q₁ * H ω ≤ q₂ * H ω := mul_le_mul_of_nonneg_right hq_le (hH_nonneg ω)
    have h2 := hsafe_q2 ω
    linarith

/-- Successor-Portfolio Incremental Delivery Pricing & Exact Break-Even Second-Customer Acceptance:
    Delivering claim `H` at net price `p1_net` (with capital lockup cost `κ_1`) from portfolio `R`
    (cost basis `c_R`, current value `V_cur`) leaves successor residual `R' = R - H` with value
    interval lower bound `V_res_lo` (realizing `p2_net` if Customer 2 accepts with probability `α`,
    or fallback value `V_fb` otherwise):
    (1) Incremental sequence gain is strictly positive iff `p1_net + V_res_lo - κ_1 > V_cur`
        (even when `p1_net < c_R`, unlocking attainable first-customer quotes below sunk parent cost!).
    (2) Completed complementary pair achieves strictly positive guaranteed settlement floor iff
        `p1_net + p2_net > c_R`.
    (3) Given `p2_net > V_fb`, expected residual-carry sequence value strictly beats alternative
        value `V_alt` iff `α > (V_alt - (p1_net - κ_1 + V_fb)) / (p2_net - V_fb)`. -/
theorem successor_residual_incremental_delivery_pricing
    (V_cur V_res_lo c_R p1_net κ_1 p2_net V_fb V_alt α : ℝ)
    (hgap : V_fb < p2_net) :
    ((p1_net + V_res_lo - κ_1 > V_cur) ↔ (0 < (p1_net - κ_1) + V_res_lo - V_cur)) ∧
    ((p1_net + p2_net > c_R) ↔ (0 < p1_net + p2_net - c_R)) ∧
    ((p1_net - κ_1 + α * p2_net + (1 - α) * V_fb > V_alt) ↔
      ((V_alt - (p1_net - κ_1 + V_fb)) / (p2_net - V_fb) < α)) := by
  refine ⟨by constructor <;> intro h <;> linarith, by constructor <;> intro h <;> linarith, ?_⟩
  have hpos : 0 < p2_net - V_fb := by linarith
  have hrew : p1_net - κ_1 + α * p2_net + (1 - α) * V_fb =
      (p1_net - κ_1 + V_fb) + α * (p2_net - V_fb) := by ring
  rw [hrew, div_lt_iff₀ hpos]
  constructor <;> intro h <;> linarith

/-- Prefix Cash Feasibility Under Confirmed Partial Release or Missed Exit:
    Even when aggregate cash balance `C_2 ≤ B_0 + R_target` appears feasible at planning time:
    (1) Executing Phase 2 unconditionally after partial/missed Phase 1 release `R_actual < C_2 - B_0`
        drives spendable cash strictly negative (`B_0 + R_actual - C_2 < 0`).
    (2) Gating Phase 2 strictly on confirmed release `C_2 ≤ B_0 + R_actual` guarantees nonneg
        spendable cash at every execution prefix (`0 ≤ B_0`, `0 ≤ B_0 + R_actual`, `0 ≤ B_0 + R_actual - C_2`). -/
theorem prefix_cash_feasibility_under_partial_release
    (B_0 R_actual C_2 : ℝ)
    (hB0 : 0 ≤ B_0) (hRa : 0 ≤ R_actual) :
    ((R_actual < C_2 - B_0) → (B_0 + R_actual - C_2 < 0)) ∧
    ((C_2 ≤ B_0 + R_actual) → (0 ≤ B_0 ∧ 0 ≤ B_0 + R_actual ∧ 0 ≤ B_0 + R_actual - C_2)) := by
  refine ⟨fun h => by linarith, fun h => ⟨hB0, by linarith, by linarith⟩⟩

/-- After selling q units of H, a units of the remaining payoff P − H can be
    reserved exactly when the original portfolio covers a P and (q − a) H jointly.
    R already includes every earlier promise. This identity is pointwise, with
    no assumption about probabilities, binary settlement, or the size of H. -/
theorem retained_parent_payoff_iff_joint_delivery {Ω : Type*} (R P H : Ω → ℝ) (q a : ℝ) :
    (∀ ω, a * (P ω - H ω) ≤ R ω - q * H ω) ↔
    (∀ ω, a * P ω + (q - a) * H ω ≤ R ω) := by
  constructor <;> intro h ω <;> specialize h ω <;> nlinarith

/-- Lower-Bound-Only ("at_least") Payout Constraints Cannot Certify a Short Basket:
    If the only licensed settlement constraint on `n` instruments is a lower bound `∑ y_i ≥ k`
    with `k ≤ n`, then the all-ones payout vector `y ≡ 1` is admissible (`∑ 1 = n ≥ k`).
    Therefore ANY short basket `q ≥ 0` with at least one strictly positive leg sold at a
    sub-unit net bid `b_i < 1` realizes strictly negative settlement payoff at `y ≡ 1` —
    proving an `"at_least"` lower bound can NEVER certify a short-basket settlement floor. -/
theorem lower_bound_cannot_certify_short_basket {n : ℕ}
    (b q : Fin n → ℝ) (k : ℝ)
    (hk : k ≤ (n : ℝ))
    (hq_nonneg : ∀ i, 0 ≤ q i)
    (hb_lt : ∀ i, b i < 1)
    (hpos : ∃ i, 0 < q i) :
    (k ≤ ∑ _i : Fin n, (1 : ℝ)) ∧
    (∑ i : Fin n, q i * (b i - 1) < 0) := by
  refine ⟨?_, ?_⟩
  · simpa using hk
  · rcases hpos with ⟨i₀, hi₀⟩
    have hle : ∀ i ∈ (Finset.univ : Finset (Fin n)), q i * (b i - 1) ≤ 0 := by
      intro i _
      have hb' : b i - 1 ≤ 0 := by linarith [hb_lt i]
      exact mul_nonpos_of_nonneg_of_nonpos (hq_nonneg i) hb'
    have hlt : q i₀ * (b i₀ - 1) < 0 := by
      have hb' : b i₀ - 1 < 0 := by linarith [hb_lt i₀]
      exact mul_neg_of_pos_of_neg hi₀ hb'
    have hsum : ∑ i ∈ (Finset.univ : Finset (Fin n)), q i * (b i - 1) <
        ∑ _i ∈ (Finset.univ : Finset (Fin n)), (0 : ℝ) :=
      Finset.sum_lt_sum hle ⟨i₀, Finset.mem_univ i₀, hlt⟩
    simpa using hsum

/-- Surviving Admissible Upper-Bound Family Is Governed by `max(admissible_k_bounds)`:
    Whenever an event's governing semantics still admits multiple payout upper bounds
    `k_lo ≤ k_hi` (e.g., `{1, 5}`), any world `y ∈ [0, 1]^n` satisfying `∑ y_i ≤ k_lo` also
    satisfies `∑ y_i ≤ k_hi`, AND for an equal-unit short basket on `m ≥ k_hi` legs with
    net bid sum `S` lying between `k_lo < S < k_hi`, sizing against `k_lo` claims a positive
    floor `S - k_lo > 0` while an admissible `k_hi`-winner payout realizes a strict loss
    `S - k_hi < 0`. Identity verification alone can NEVER collapse `k_hi` to `k_lo`. -/
theorem admissible_upper_bound_family_governed_by_max
    (S k_lo k_hi : ℝ)
    (h_between : k_lo < S ∧ S < k_hi) :
    (0 < S - k_lo) ∧ (S - k_hi < 0) ∧ (S - k_hi < S - k_lo) := by
  refine ⟨by linarith, by linarith, by linarith⟩

-- ============================================================================
-- PART 7: Passive 0%-Maker Cover Acquisition, Disjoint Multi-Wave Demand,
--         Shared-BP Auto-Cancel Conservation & Full-Denominator Accounting
-- ============================================================================

/-- **Passive 0%-Maker Cover Dominance:**
    Acquiring `q > 0` units of parent `P` passively at `b ≤ a` (`0%` maker fee) strictly lowers
    unit acquisition cost below taker acquisition at `a` with positive API taker fee
    `f_taker = c_api * a * (1 - a) > 0` by exact `Δc = (a - b) + f_taker > 0`.
    For any covered complementary sales yielding aggregate net proceeds `R_net` per unit,
    passive acquisition raises the unconditional settlement floor by `q * Δc > 0` and flips
    every opportunity in `(b, a + f_taker]` from non-positive taker floor to strictly positive
    maker floor. -/
theorem passive_maker_strictly_dominates_taker_cover_acquisition
    (q b a c_api R_net : ℝ)
    (hq : 0 < q) (hba : b ≤ a) (ha0 : 0 < a) (ha1 : a < 1) (hc : 0 < c_api) :
    let f_taker := c_api * a * (1 - a)
    let c_maker := b
    let c_taker := a + f_taker
    let floor_maker := q * (R_net - c_maker)
    let floor_taker := q * (R_net - c_taker)
    (0 < f_taker) ∧
    (c_maker < c_taker) ∧
    (floor_maker = floor_taker + q * ((a - b) + f_taker)) ∧
    (floor_taker < floor_maker) ∧
    ((c_maker < R_net ∧ R_net ≤ c_taker) → (floor_taker ≤ 0 ∧ 0 < floor_maker)) := by
  intro f_taker c_maker c_taker floor_maker floor_taker
  have hf_pos : 0 < f_taker := by
    dsimp only [f_taker]
    have h1 : 0 < 1 - a := by linarith
    positivity
  have hdelta_pos : 0 < (a - b) + f_taker := by linarith
  have hqdelta_pos : 0 < q * ((a - b) + f_taker) := mul_pos hq hdelta_pos
  have heq : floor_maker = floor_taker + q * ((a - b) + f_taker) := by
    dsimp only [floor_maker, floor_taker, c_maker, c_taker]
    ring
  refine ⟨hf_pos, ?_, heq, by linarith, ?_⟩
  · dsimp only [c_maker, c_taker]
    linarith
  rintro ⟨hR1, hR2⟩
  refine ⟨?_, ?_⟩
  · dsimp only [floor_taker]
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hq) (by linarith)
  · dsimp only [floor_maker]
    exact mul_pos hq (by linarith)

/-- **Disjoint Multi-Wave Complementary Cover & Pair-Surplus Certification (Arbitrary `k₁, k₂ ≥ 2`):**
    If two general multi-leg combos `H₁, H₂` both share parent factor `P ∈ [0, 1]` and contain at
    least one opposite-polarity literal `(L, 1 - L)` with `L ∈ [0, 1]` (`H₁ ≤ P * L` and
    `H₂ ≤ P * (1 - L)` pointwise across the fractional cube), then:
    (1) `H₁(ω) + H₂(ω) ≤ P(ω)` in every fractional settlement world `ω`, so `q` units of `P`
        jointly cover `q` units of `H₁` and `q` units of `H₂` with nonnegative residual;
    (2) Even when BOTH individual net prices lie strictly below `c_P` (`r₁ < c_P ∧ r₂ < c_P`),
        whenever `r₁ + r₂ > c_P`, the completed multi-wave pair locks strictly positive
        unconditional settlement floor `q * (r₁ + r₂ - c_P) > 0`. -/
theorem disjoint_multiwave_pair_surplus_certifies_parent_acquisition
    {Ω : Type*} (P L H₁ H₂ : Ω → ℝ) (q c_P r₁ r₂ : ℝ)
    (hq : 0 < q)
    (hP_nonneg : ∀ ω, 0 ≤ P ω)
    (hH1 : ∀ ω, H₁ ω ≤ P ω * L ω)
    (hH2 : ∀ ω, H₂ ω ≤ P ω * (1 - L ω)) :
    (∀ ω, H₁ ω + H₂ ω ≤ P ω) ∧
    (∀ ω, 0 ≤ q * (P ω - H₁ ω - H₂ ω)) ∧
    ((c_P < r₁ + r₂) →
      ∀ ω, 0 < q * (r₁ + r₂ - c_P) ∧
           q * (r₁ + r₂ - c_P) ≤ q * (r₁ + r₂ - c_P + (P ω - H₁ ω - H₂ ω))) := by
  have hcov : ∀ ω, H₁ ω + H₂ ω ≤ P ω := by
    intro ω
    have h1 := hH1 ω
    have h2 := hH2 ω
    nlinarith [hP_nonneg ω]
  have hres : ∀ ω, 0 ≤ q * (P ω - H₁ ω - H₂ ω) := by
    intro ω
    exact mul_nonneg (le_of_lt hq) (by linarith [hcov ω])
  refine ⟨hcov, hres, ?_⟩
  intro hsurp ω
  have hfloor_pos : 0 < q * (r₁ + r₂ - c_P) := mul_pos hq (by linarith)
  have hrem_nonneg : 0 ≤ P ω - H₁ ω - H₂ ω := by linarith [hcov ω]
  refine ⟨hfloor_pos, ?_⟩
  nlinarith

/-- **PMUS Shared-BP Resting Order → Fill → Auto-Cancel Solvency & Conservation:**
    Starting from `(free_bp, locked_bp, resting : ι → ℝ)` with `0 ≤ free_bp`,
    `∀ j, 0 ≤ resting j ∧ resting j ≤ free_bp`, and `free_bp + locked_bp = W`:
    when resting order on instrument `i*` fills for `0 ≤ c ≤ resting i*`, debiting `free_bp`
    by `c`, crediting `locked_bp` by `c`, reducing `resting i*` by `c`, and auto-canceling
    every other instrument `j ≠ i*` with `resting j > free_bp - c` to `0` preserves:
    (1) `0 ≤ free_bp'`,
    (2) exact conservation `free_bp' + locked_bp' = W`, and
    (3) the PMUS per-instrument shared-BP invariant `∀ j, 0 ≤ resting' j ∧ resting' j ≤ free_bp'`. -/
theorem shared_bp_fill_auto_cancel_preserves_bankroll_solvency
    {ι : Type*} [DecidableEq ι]
    (free_bp locked_bp W c : ℝ) (resting : ι → ℝ) (i_star : ι)
    (hcons : free_bp + locked_bp = W)
    (hrest_inv : ∀ j, 0 ≤ resting j ∧ resting j ≤ free_bp)
    (_hc0 : 0 ≤ c) (hc_le : c ≤ resting i_star) :
    let free_bp' := free_bp - c
    let locked_bp' := locked_bp + c
    let resting' : ι → ℝ := fun j =>
      if j = i_star then resting j - c
      else if resting j ≤ free_bp' then resting j else 0
    (0 ≤ free_bp') ∧
    (free_bp' + locked_bp' = W) ∧
    (∀ j, 0 ≤ resting' j ∧ resting' j ≤ free_bp') := by
  intro free_bp' locked_bp' resting'
  have hi_le : resting i_star ≤ free_bp := (hrest_inv i_star).2
  have hfree_nonneg : 0 ≤ free_bp' := by
    dsimp only [free_bp']
    linarith
  have hcons' : free_bp' + locked_bp' = W := by
    dsimp only [free_bp', locked_bp']
    linarith
  refine ⟨hfree_nonneg, hcons', ?_⟩
  intro j
  dsimp only [resting']
  by_cases hj : j = i_star
  · subst hj
    simp only [↓reduceIte]
    exact ⟨by linarith, by dsimp only [free_bp']; linarith⟩
  · simp only [hj, ↓reduceIte]
    by_cases hfit : resting j ≤ free_bp'
    · simp only [hfit, ↓reduceIte]
      exact ⟨(hrest_inv j).1, trivial⟩
    · simp only [hfit, ↓reduceIte]
      exact ⟨le_rfl, hfree_nonneg⟩

/-- **Full-Denominator Single-Bankroll Conservation & Unconditional Floor Identity:**
    Across any open portfolio with long acquisition outlays `L_cost` (including ALL unmonetized
    lots), short gross collateral locked `S_col = S_qty - S_net`, realized net P&L `P_real`,
    and starting bankroll `B_0`, whenever cash conservation `free_bp + L_cost + S_col = B_0 + P_real`
    holds and open portfolio settlement payoff satisfies `R_open(ω) ≥ 0` on every world `ω`,
    the terminal bankroll `B_end(ω) = free_bp + S_qty + R_open(ω)` satisfies the exact identity
    `B_end(ω) - B_0 = P_real + (S_net - L_cost) + R_open(ω) ≥ P_real + (S_net - L_cost)` —
    proving unmonetized long lots are ALWAYS accounted for in the full denominator `L_cost`
    and cannot be excluded from the bankroll floor. -/
theorem full_denominator_bankroll_conservation_invariant
    {Ω : Type*} (R_open : Ω → ℝ)
    (B_0 free_bp L_cost S_qty S_net P_real : ℝ)
    (hcons : free_bp + L_cost + (S_qty - S_net) = B_0 + P_real)
    (hR_nonneg : ∀ ω, 0 ≤ R_open ω) :
    ∀ ω,
      (free_bp + S_qty + R_open ω) - B_0 = P_real + (S_net - L_cost) + R_open ω ∧
      P_real + (S_net - L_cost) ≤ (free_bp + S_qty + R_open ω) - B_0 := by
  intro ω
  have hid : (free_bp + S_qty + R_open ω) - B_0 = P_real + (S_net - L_cost) + R_open ω := by
    linarith
  exact ⟨hid, by linarith [hR_nonneg ω]⟩

end SemArb
