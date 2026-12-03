import SemArb.NormativeClash

/-!
# Wave 2C Compiler Soundness, Amendment Widening Monotonicity, and Cross-Evaluation Bounds

Formally establishes the algebraic invariance and monotonicity laws underlying the
Wave 2C universal rulebook compiler, governance-aware amendment workspace, and
active decision-consequential disagreement engine:

1. `equivalent_programs_equal_arb`: two rulebook programs with identical world-level
   payoff boxes induce identical credal polytopes `P_N` and identical primal/dual
   arbitrage values in `EReal` (justifying semantic equivalence checking and
   incremental cache reuse).
2. `payoff_widening_monotone`: widening world-level payoff boxes (e.g., an amendment
   introducing an unprioritized `kRule` clash box containing the prior payoff)
   monotonically enlarges `P_N` and monotonically lowers both primal and dual
   arbitrage values.
3. `world_widening_monotone`: embedding a restricted factual world set `Ω₁` into a
   widened world set `Ω₂` (retracting an over-restrictive factual assumption)
   monotonically enlarges `P_N` and monotonically lowers both primal and dual
   arbitrage values.
4. `cross_eval_phantom_profit_bound`: a single distinguishing witness world `ω*`
   under the true specification `specs₂` upper-bounds every certified surplus of `w`;
   whenever `advPayoff specs₂ w ω* - C w < 0`, no positive riskless arbitrage
   certificate can exist under `specs₂` (exposing phantom-profit traps).

All proofs compile with zero `sorry`s.
-/

namespace SemArb

open scoped BigOperators

section CompilerSoundness

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]
variable {n : ℕ}

/-- Theorem 2C.1 (Semantic Equivalence Invariance):
    Two compiled contract families with identical world payoff bounds induce the
    exact same credal polytope `P_N`, primal arbitrage value, and dual value. -/
theorem equivalent_programs_equal_arb
    (specs₁ specs₂ : Fin n → ContractSpec Ω)
    (domC : Set (Fin n → ℝ)) (C : (Fin n → ℝ) → ℝ)
    (h_eq : ∀ i ω, contractWorldBounds (specs₁ i) ω = contractWorldBounds (specs₂ i) ω) :
    normativeCredalPolytope specs₁ = normativeCredalPolytope specs₂ ∧
    primalClashArbEReal specs₁ domC C = primalClashArbEReal specs₂ domC C ∧
    dualClashArbEReal specs₁ domC C = dualClashArbEReal specs₂ domC C := by
  have hbox : ∀ ω, worldPayoffBox specs₁ ω = worldPayoffBox specs₂ ω := by
    intro ω
    ext y
    simp only [worldPayoffBox, Set.mem_setOf_eq, h_eq]
  have hpoly : normativeCredalPolytope specs₁ = normativeCredalPolytope specs₂ := by
    unfold normativeCredalPolytope
    simp only [hbox]
  have hadv : ∀ w ω, advPayoff specs₁ w ω = advPayoff specs₂ w ω := by
    intro w ω
    unfold advPayoff
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h_eq i ω]
  have hprimal : primalClashArbEReal specs₁ domC C = primalClashArbEReal specs₂ domC C := by
    unfold primalClashArbEReal
    congr 1
    ext v
    simp only [Set.mem_setOf_eq, hadv]
  have hdual : dualClashArbEReal specs₁ domC C = dualClashArbEReal specs₂ domC C := by
    unfold dualClashArbEReal
    rw [hpoly]
  exact ⟨hpoly, hprimal, hdual⟩

omit [Fintype Ω] [Nonempty Ω] in
/-- Coordinatewise payoff-box widening lowers adversarial payoff in every world. -/
lemma advPayoff_anti_of_box_widening
    (specs₁ specs₂ : Fin n → ContractSpec Ω)
    (h_wide : ∀ i ω,
      (contractWorldBounds (specs₂ i) ω).1 ≤ (contractWorldBounds (specs₁ i) ω).1 ∧
      (contractWorldBounds (specs₁ i) ω).2 ≤ (contractWorldBounds (specs₂ i) ω).2)
    (w : Fin n → ℝ) (ω : Ω) :
    advPayoff specs₂ w ω ≤ advPayoff specs₁ w ω := by
  unfold advPayoff
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 := (h_wide i ω).1
  have h2 := (h_wide i ω).2
  have hpos : 0 ≤ max 0 (w i) := le_max_left 0 (w i)
  have hneg : 0 ≤ max 0 (-w i) := le_max_left 0 (-w i)
  have m1 : max 0 (w i) * (contractWorldBounds (specs₂ i) ω).1 ≤
      max 0 (w i) * (contractWorldBounds (specs₁ i) ω).1 :=
    mul_le_mul_of_nonneg_left h1 hpos
  have m2 : max 0 (-w i) * (contractWorldBounds (specs₁ i) ω).2 ≤
      max 0 (-w i) * (contractWorldBounds (specs₂ i) ω).2 :=
    mul_le_mul_of_nonneg_left h2 hneg
  linarith

/-- Theorem 2C.2 (Payoff-Box Widening Monotonicity):
    Widening contract payoff boxes (`I₁(ω) ⊆ I₂(ω)` for every world `ω`) enlarges
    `P_N` and can only decrease both primal and dual arbitrage values. -/
theorem payoff_widening_monotone
    (specs₁ specs₂ : Fin n → ContractSpec Ω)
    (domC : Set (Fin n → ℝ)) (C : (Fin n → ℝ) → ℝ)
    (h_wide : ∀ i ω,
      (contractWorldBounds (specs₂ i) ω).1 ≤ (contractWorldBounds (specs₁ i) ω).1 ∧
      (contractWorldBounds (specs₁ i) ω).2 ≤ (contractWorldBounds (specs₂ i) ω).2) :
    normativeCredalPolytope specs₁ ⊆ normativeCredalPolytope specs₂ ∧
    primalClashArbEReal specs₂ domC C ≤ primalClashArbEReal specs₁ domC C ∧
    dualClashArbEReal specs₂ domC C ≤ dualClashArbEReal specs₁ domC C := by
  have hpoly : normativeCredalPolytope specs₁ ⊆ normativeCredalPolytope specs₂ := by
    unfold normativeCredalPolytope
    refine convexHull_mono ?_
    refine Set.iUnion_mono fun ω => ?_
    intro y hy i
    exact ⟨le_trans (h_wide i ω).1 (hy i).1, le_trans (hy i).2 (h_wide i ω).2⟩
  have hprimal : primalClashArbEReal specs₂ domC C ≤ primalClashArbEReal specs₁ domC C := by
    unfold primalClashArbEReal
    refine sSup_le ?_
    rintro _ ⟨w, hw, rfl⟩
    have hinf :
        Finset.inf' Finset.univ Finset.univ_nonempty (fun ω => advPayoff specs₂ w ω) ≤
        Finset.inf' Finset.univ Finset.univ_nonempty (fun ω => advPayoff specs₁ w ω) := by
      refine Finset.le_inf' Finset.univ_nonempty _ fun ω _ => ?_
      exact le_trans (Finset.inf'_le (fun ω' => advPayoff specs₂ w ω') (Finset.mem_univ ω))
        (advPayoff_anti_of_box_widening specs₁ specs₂ h_wide w ω)
    have hle :
        ((Finset.inf' Finset.univ Finset.univ_nonempty (fun ω => advPayoff specs₂ w ω) - C w : ℝ) : EReal) ≤
        ((Finset.inf' Finset.univ Finset.univ_nonempty (fun ω => advPayoff specs₁ w ω) - C w : ℝ) : EReal) :=
      EReal.coe_le_coe_iff.mpr (by linarith)
    exact le_trans hle (le_sSup ⟨w, hw, rfl⟩)
  have hdual : dualClashArbEReal specs₂ domC C ≤ dualClashArbEReal specs₁ domC C := by
    unfold dualClashArbEReal
    refine le_sInf ?_
    rintro _ ⟨p, hp, rfl⟩
    exact sInf_le ⟨p, hpoly hp, rfl⟩
  exact ⟨hpoly, hprimal, hdual⟩

/-- Pull back a contract specification along a world-set embedding `embed : Ω₁ → Ω₂`. -/
def pullbackSpec {Ω₁ Ω₂ : Type*} (embed : Ω₁ → Ω₂) (c : ContractSpec Ω₂) : ContractSpec Ω₁ where
  rule := fun ω => c.rule (embed ω)
  disputeMap := c.disputeMap
  disputeBand := c.disputeBand

/-- Theorem 2C.3 (World-Set Widening Monotonicity):
    Retracting an over-restrictive factual assumption (`embed : Ω₁ → Ω₂` embedding
    the narrower world set `Ω₁` into the widened world set `Ω₂`) enlarges `P_N`
    and can only decrease both primal and dual arbitrage values. -/
theorem world_widening_monotone
    {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Nonempty Ω₁] [Fintype Ω₂] [Nonempty Ω₂]
    (embed : Ω₁ → Ω₂)
    (specs₂ : Fin n → ContractSpec Ω₂)
    (domC : Set (Fin n → ℝ)) (C : (Fin n → ℝ) → ℝ) :
    let specs₁ : Fin n → ContractSpec Ω₁ := fun i => pullbackSpec embed (specs₂ i)
    normativeCredalPolytope specs₁ ⊆ normativeCredalPolytope specs₂ ∧
    primalClashArbEReal specs₂ domC C ≤ primalClashArbEReal specs₁ domC C ∧
    dualClashArbEReal specs₂ domC C ≤ dualClashArbEReal specs₁ domC C := by
  intro specs₁
  have hbounds : ∀ i (ω : Ω₁),
      contractWorldBounds (specs₁ i) ω = contractWorldBounds (specs₂ i) (embed ω) := by
    intro i ω
    rfl
  have hbox : ∀ ω : Ω₁, worldPayoffBox specs₁ ω = worldPayoffBox specs₂ (embed ω) := by
    intro ω
    ext y
    simp only [worldPayoffBox, Set.mem_setOf_eq, hbounds]
  have hpoly : normativeCredalPolytope specs₁ ⊆ normativeCredalPolytope specs₂ := by
    unfold normativeCredalPolytope
    refine convexHull_mono ?_
    intro y hy
    rcases Set.mem_iUnion.mp hy with ⟨ω, hmem⟩
    rw [hbox ω] at hmem
    exact Set.mem_iUnion.mpr ⟨embed ω, hmem⟩
  have hadv : ∀ w (ω : Ω₁), advPayoff specs₁ w ω = advPayoff specs₂ w (embed ω) := by
    intro w ω
    unfold advPayoff
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hbounds i ω]
  have hprimal : primalClashArbEReal specs₂ domC C ≤ primalClashArbEReal specs₁ domC C := by
    unfold primalClashArbEReal
    refine sSup_le ?_
    rintro _ ⟨w, hw, rfl⟩
    have hinf :
        Finset.inf' Finset.univ Finset.univ_nonempty (fun ω : Ω₂ => advPayoff specs₂ w ω) ≤
        Finset.inf' Finset.univ Finset.univ_nonempty (fun ω : Ω₁ => advPayoff specs₁ w ω) := by
      refine Finset.le_inf' Finset.univ_nonempty _ fun ω _ => ?_
      rw [hadv w ω]
      exact Finset.inf'_le (fun ω' : Ω₂ => advPayoff specs₂ w ω') (Finset.mem_univ (embed ω))
    have hle :
        ((Finset.inf' Finset.univ Finset.univ_nonempty (fun ω : Ω₂ => advPayoff specs₂ w ω) - C w : ℝ) : EReal) ≤
        ((Finset.inf' Finset.univ Finset.univ_nonempty (fun ω : Ω₁ => advPayoff specs₁ w ω) - C w : ℝ) : EReal) :=
      EReal.coe_le_coe_iff.mpr (by linarith)
    exact le_trans hle (le_sSup ⟨w, hw, rfl⟩)
  have hdual : dualClashArbEReal specs₂ domC C ≤ dualClashArbEReal specs₁ domC C := by
    unfold dualClashArbEReal
    refine le_sInf ?_
    rintro _ ⟨p, hp, rfl⟩
    exact sInf_le ⟨p, hpoly hp, rfl⟩
  exact ⟨hpoly, hprimal, hdual⟩

omit [Fintype Ω] [Nonempty Ω] in
/-- Theorem 2C.4 (Cross-Evaluation Phantom-Profit Bound):
    For any portfolio `w`, any distinguishing witness world `ω* : Ω` under the true
    specification `specs₂` upper-bounds every valid lower bound `v_LB` for `w`.
    Whenever `advPayoff specs₂ w ω* - C w < 0`, no positive riskless profit
    certificate can exist for `w` under `specs₂`. -/
theorem cross_eval_phantom_profit_bound
    (specs₂ : Fin n → ContractSpec Ω)
    (C : (Fin n → ℝ) → ℝ)
    (w : Fin n → ℝ) (v_LB : ℝ) (ω_star : Ω)
    (h_lb : ∀ ω : Ω, v_LB ≤ advPayoff specs₂ w ω) :
    v_LB - C w ≤ advPayoff specs₂ w ω_star - C w ∧
    (advPayoff specs₂ w ω_star - C w < 0 → v_LB - C w < 0) := by
  have h1 : v_LB ≤ advPayoff specs₂ w ω_star := h_lb ω_star
  exact ⟨by linarith, fun hneg => by linarith⟩

end CompilerSoundness

end SemArb
