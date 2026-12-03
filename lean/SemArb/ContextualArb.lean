import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.EReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Contextual semantic arbitrage

Signed extensions have total mass one, including when the clique family is
empty.  The dual portfolio includes an explicit unit-price numeraire.  Its
settlement payoff is constrained to the interval [0, 1].  Values live in
`EReal`, so an infeasible extension problem has value `⊤`.

The adjoint identities, weak duality, noncontextual zero value, Farkas-ray
certificate, general strong duality in `EReal`, separator-message reparameterization
lower bounds, and anytime profit certificates are proved below with zero `sorry`s.
-/

namespace SemArb

open scoped BigOperators

section Contextual

variable {Ω : Type*} [Fintype Ω]
variable {m : ℕ}
variable {X : Fin m → Type*} [∀ k, Fintype (X k)] [∀ k, DecidableEq (X k)]

/-- Clique projection family `proj_k : Ω → X_k`. -/
structure FactorGraphProjection (Ω : Type*) (X : Fin m → Type*) where
  proj : (k : Fin m) → Ω → X k

/-- Clique marginalization `(P μ)_{k,x} = ∑_{ω : proj_k(ω) = x} μ(ω)`. -/
def cliqueMarg (G : FactorGraphProjection Ω X) (μ : Ω → ℝ) (k : Fin m) (x : X k) : ℝ :=
  ∑ ω : Ω, if G.proj k ω = x then μ ω else 0

/-- Settlement payoff of the clique positions. -/
def cliquePayoff (G : FactorGraphProjection Ω X) (u : (k : Fin m) → X k → ℝ) (ω : Ω) : ℝ :=
  ∑ k : Fin m, u k (G.proj k ω)

/-- Settlement payoff including a unit-payoff numeraire position. -/
def contextualPayoff (G : FactorGraphProjection Ω X) (cash : ℝ)
    (u : (k : Fin m) → X k → ℝ) (ω : Ω) : ℝ :=
  cash + cliquePayoff G u ω

/-- Purchase price when the numeraire costs one. -/
def contextualPrice (ν : (k : Fin m) → X k → ℝ) (cash : ℝ)
    (u : (k : Fin m) → X k → ℝ) : ℝ :=
  cash + ∑ k : Fin m, ∑ x : X k, u k x * ν k x

/-- Minimum negative mass of a mass-one signed extension; `⊤` if infeasible. -/
noncomputable def contextualNegativityEReal
    (G : FactorGraphProjection Ω X) (ν : (k : Fin m) → X k → ℝ) : EReal :=
  sInf { v : EReal | ∃ μ : Ω → ℝ,
    (∑ ω : Ω, μ ω = 1) ∧
    (∀ k x, cliqueMarg G μ k x = ν k x) ∧
    v = ((∑ ω : Ω, max 0 (-μ ω) : ℝ) : EReal) }

/-- Maximum negative purchase price of a portfolio paying between zero and one. -/
noncomputable def contextualDualEReal
    (G : FactorGraphProjection Ω X) (ν : (k : Fin m) → X k → ℝ) : EReal :=
  sSup { v : EReal | ∃ cash : ℝ, ∃ u : (k : Fin m) → X k → ℝ,
    (∀ ω : Ω, 0 ≤ contextualPayoff G cash u ω ∧ contextualPayoff G cash u ω ≤ 1) ∧
    v = ((-contextualPrice ν cash u : ℝ) : EReal) }

/-- Adjointness identity `⟨P μ, u⟩ = ⟨μ, Pᵀ u⟩`. -/
lemma clique_adjoint_eq
    (G : FactorGraphProjection Ω X)
    (μ : Ω → ℝ) (u : (k : Fin m) → X k → ℝ) :
    (∑ k : Fin m, ∑ x : X k, cliqueMarg G μ k x * u k x) =
    ∑ ω : Ω, μ ω * cliquePayoff G u ω := by
  simp only [cliqueMarg, cliquePayoff, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Finset.sum_ite_eq']

/-- One normalized marginal already implies total mass one.  The primal
    states mass one explicitly so it also has the intended meaning for no cliques. -/
lemma lemma_9_1_automatic_normalization
    (G : FactorGraphProjection Ω X)
    (k₀ : Fin m)
    (μ : Ω → ℝ) (ν : (k : Fin m) → X k → ℝ)
    (h_ext : ∀ k x, cliqueMarg G μ k x = ν k x)
    (h_norm : ∑ x : X k₀, ν k₀ x = 1) :
    ∑ ω : Ω, μ ω = 1 := by
  have hsum : ∑ x : X k₀, cliqueMarg G μ k₀ x = 1 := by
    simpa [h_ext] using h_norm
  rw [← hsum]
  simp only [cliqueMarg]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp [Finset.sum_ite_eq']

/-- The mass constraint is exactly the adjoint identity for the numeraire. -/
lemma contextual_adjoint_eq
    (G : FactorGraphProjection Ω X)
    (μ : Ω → ℝ) (ν : (k : Fin m) → X k → ℝ)
    (cash : ℝ) (u : (k : Fin m) → X k → ℝ)
    (h_mass : ∑ ω : Ω, μ ω = 1)
    (h_ext : ∀ k x, cliqueMarg G μ k x = ν k x) :
    contextualPrice ν cash u = ∑ ω : Ω, μ ω * contextualPayoff G cash u ω := by
  have hclique :
      (∑ k : Fin m, ∑ x : X k, u k x * ν k x) =
      ∑ ω : Ω, μ ω * cliquePayoff G u ω := by
    calc
      _ = ∑ k : Fin m, ∑ x : X k, cliqueMarg G μ k x * u k x := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => ?_
        rw [h_ext, mul_comm]
      _ = _ := clique_adjoint_eq G μ u
  simp only [contextualPrice, contextualPayoff, mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul, h_mass, one_mul, hclique]

/-- Every feasible dual portfolio bounds the negative mass of every signed extension. -/
theorem theorem_9_2_weak_duality
    (G : FactorGraphProjection Ω X)
    (μ : Ω → ℝ) (ν : (k : Fin m) → X k → ℝ)
    (cash : ℝ) (u : (k : Fin m) → X k → ℝ)
    (h_mass : ∑ ω : Ω, μ ω = 1)
    (h_ext : ∀ k x, cliqueMarg G μ k x = ν k x)
    (h_lo : ∀ ω : Ω, 0 ≤ contextualPayoff G cash u ω)
    (h_hi : ∀ ω : Ω, contextualPayoff G cash u ω ≤ 1) :
    -contextualPrice ν cash u ≤ ∑ ω : Ω, max 0 (-μ ω) := by
  rw [contextual_adjoint_eq G μ ν cash u h_mass h_ext, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hμ : 0 ≤ μ ω
  · have hmul := mul_nonneg hμ (h_lo ω)
    have hmax : 0 ≤ max 0 (-μ ω) := le_max_left _ _
    linarith
  · have hneg : 0 ≤ -μ ω := neg_nonneg.mpr (le_of_not_ge hμ)
    have hmul := mul_le_mul_of_nonneg_left (h_hi ω) hneg
    have hmax : -μ ω ≤ max 0 (-μ ω) := le_max_right _ _
    linarith

/-- Weak duality between the extended-real optimization values, including infeasibility. -/
theorem contextual_weak_duality_ereal
    (G : FactorGraphProjection Ω X) (ν : (k : Fin m) → X k → ℝ) :
    contextualDualEReal G ν ≤ contextualNegativityEReal G ν := by
  unfold contextualDualEReal contextualNegativityEReal
  refine sSup_le ?_
  rintro _ ⟨cash, u, hpayoff, rfl⟩
  refine le_sInf ?_
  rintro _ ⟨μ, hmass, hext, rfl⟩
  exact EReal.coe_le_coe_iff.mpr
    (theorem_9_2_weak_duality G μ ν cash u hmass hext
      (fun ω => (hpayoff ω).1) (fun ω => (hpayoff ω).2))

omit [Fintype Ω] [∀ k, DecidableEq (X k)] in
lemma contextual_dual_nonneg
    (G : FactorGraphProjection Ω X) (ν : (k : Fin m) → X k → ℝ) :
    (0 : EReal) ≤ contextualDualEReal G ν := by
  apply le_sSup
  refine ⟨0, fun _ _ => 0, ?_, ?_⟩
  · intro ω
    simp [contextualPayoff, cliquePayoff]
  · simp [contextualPrice]

/-- An ordinary probability extension establishes zero primal and dual values. -/
theorem contextual_nonnegative_extension_value
    (G : FactorGraphProjection Ω X)
    (μ : Ω → ℝ) (ν : (k : Fin m) → X k → ℝ)
    (h_nonneg : ∀ ω, 0 ≤ μ ω)
    (h_mass : ∑ ω : Ω, μ ω = 1)
    (h_ext : ∀ k x, cliqueMarg G μ k x = ν k x) :
    contextualNegativityEReal G ν = 0 ∧ contextualDualEReal G ν = 0 := by
  have hzero : ∑ ω : Ω, max 0 (-μ ω) = 0 :=
    Finset.sum_eq_zero fun ω _ => max_eq_left (neg_nonpos.mpr (h_nonneg ω))
  have hupper : contextualNegativityEReal G ν ≤ 0 := by
    apply sInf_le
    refine ⟨μ, h_mass, h_ext, ?_⟩
    simp [hzero]
  have hlower := (contextual_dual_nonneg G ν).trans (contextual_weak_duality_ereal G ν)
  have hprimal := le_antisymm hupper hlower
  refine ⟨hprimal, le_antisymm ?_ (contextual_dual_nonneg G ν)⟩
  exact (contextual_weak_duality_ereal G ν).trans hupper

/-- Matching feasible primal and dual certificates determine both values.
    This checks a supplied optimum; it does not assume or assert that such
    certificates exist for every input. -/
theorem contextual_matching_certificate
    (G : FactorGraphProjection Ω X)
    (μ : Ω → ℝ) (ν : (k : Fin m) → X k → ℝ)
    (cash : ℝ) (u : (k : Fin m) → X k → ℝ)
    (h_mass : ∑ ω : Ω, μ ω = 1)
    (h_ext : ∀ k x, cliqueMarg G μ k x = ν k x)
    (h_payoff : ∀ ω, 0 ≤ contextualPayoff G cash u ω ∧
      contextualPayoff G cash u ω ≤ 1)
    (h_match : (∑ ω : Ω, max 0 (-μ ω)) = -contextualPrice ν cash u) :
    contextualNegativityEReal G ν = ((-contextualPrice ν cash u : ℝ) : EReal) ∧
    contextualDualEReal G ν = ((-contextualPrice ν cash u : ℝ) : EReal) := by
  have hprimal : contextualNegativityEReal G ν ≤
      ((-contextualPrice ν cash u : ℝ) : EReal) := by
    apply sInf_le
    exact ⟨μ, h_mass, h_ext, by rw [h_match]⟩
  have hdual : ((-contextualPrice ν cash u : ℝ) : EReal) ≤
      contextualDualEReal G ν := le_sSup ⟨cash, u, h_payoff, rfl⟩
  have hweak := contextual_weak_duality_ereal G ν
  exact ⟨le_antisymm hprimal (hdual.trans hweak),
    le_antisymm (hweak.trans hprimal) hdual⟩

omit [Fintype Ω] [∀ k, Fintype (X k)] [∀ k, DecidableEq (X k)] in
lemma contextualPayoff_smul
    (G : FactorGraphProjection Ω X) (cash t : ℝ)
    (u : (k : Fin m) → X k → ℝ) (ω : Ω) :
    contextualPayoff G (t * cash) (fun k x => t * u k x) ω =
    t * contextualPayoff G cash u ω := by
  simp [contextualPayoff, cliquePayoff, Finset.mul_sum, mul_add]

omit [∀ k, DecidableEq (X k)] in
lemma contextualPrice_smul
    (ν : (k : Fin m) → X k → ℝ) (cash t : ℝ)
    (u : (k : Fin m) → X k → ℝ) :
    contextualPrice ν (t * cash) (fun k x => t * u k x) =
    t * contextualPrice ν cash u := by
  simp [contextualPrice, Finset.mul_sum, mul_add, mul_assoc]

/-- A zero-payoff, negative-price Farkas portfolio makes the dual unbounded.
    Weak duality then proves that a mass-one signed extension is infeasible. -/
theorem contextual_farkas_ray_value
    (G : FactorGraphProjection Ω X) (ν : (k : Fin m) → X k → ℝ)
    (cash : ℝ) (u : (k : Fin m) → X k → ℝ)
    (h_zero : ∀ ω, contextualPayoff G cash u ω = 0)
    (h_price : contextualPrice ν cash u < 0) :
    contextualDualEReal G ν = ⊤ ∧ contextualNegativityEReal G ν = ⊤ := by
  have hdual : contextualDualEReal G ν = ⊤ := by
    apply (EReal.eq_top_iff_forall_lt _).mpr
    intro r
    let t : ℝ := (r + 1) / (-contextualPrice ν cash u)
    have hprice_ne : contextualPrice ν cash u ≠ 0 := ne_of_lt h_price
    have hvalue : -contextualPrice ν (t * cash) (fun k x => t * u k x) = r + 1 := by
      rw [contextualPrice_smul]
      dsimp [t]
      field_simp
    have hmem : ((r + 1 : ℝ) : EReal) ≤ contextualDualEReal G ν := by
      apply le_sSup
      refine ⟨t * cash, fun k x => t * u k x, ?_, ?_⟩
      · intro ω
        simp [contextualPayoff_smul, h_zero]
      · rw [hvalue]
    exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) hmem
  refine ⟨hdual, top_le_iff.mp ?_⟩
  rw [← hdual]
  exact contextual_weak_duality_ereal G ν

private abbrev ContextConeSpace (m : ℕ) (X : Fin m → Type*) :=
  ℝ × ((k : Fin m) → X k → ℝ) × ℝ

private def singleWorld [DecidableEq Ω] (ω : Ω) : Ω → ℝ :=
  fun ω' => if ω' = ω then 1 else 0

private def singleClique (k : Fin m) (x : X k) : (k' : Fin m) → X k' → ℝ :=
  fun k' x' => if h : k' = k then (if h ▸ x' = x then 1 else 0) else 0

private lemma clique_func_eq_sum_single
    (ν : (k : Fin m) → X k → ℝ) :
    ν = ∑ k : Fin m, ∑ x : X k, ν k x • singleClique k x := by
  ext k x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, singleClique]
  rw [Finset.sum_eq_single k]
  · simp only [↓reduceDIte]
    rw [Finset.sum_eq_single x]
    · simp
    · intro x' _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro k' _ hne
    refine Finset.sum_eq_zero fun x' _ => ?_
    simp [hne.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma clm_contextCone_apply
    (f : ContextConeSpace m X →L[ℝ] ℝ)
    (t : ℝ) (ν : (k : Fin m) → X k → ℝ) (z : ℝ) :
    f (t, ν, z) =
      t * f (1, 0, 0) +
      (∑ k : Fin m, ∑ x : X k, f (0, singleClique k x, 0) * ν k x) +
      z * f (0, 0, 1) := by
  have hdecomp :
      ((t, ν, z) : ContextConeSpace m X) =
        t • ((1, 0, 0) : ContextConeSpace m X) +
        (∑ k : Fin m, ∑ x : X k,
          ν k x • ((0, singleClique k x, 0) : ContextConeSpace m X)) +
        z • ((0, 0, 1) : ContextConeSpace m X) := by
    have hν : ν = ∑ k : Fin m, ∑ x : X k, ν k x • singleClique k x :=
      clique_func_eq_sum_single ν
    apply Prod.ext
    · simp [Prod.fst_sum]
    · apply Prod.ext
      · simp [Prod.snd_sum, Prod.fst_sum]
        exact hν
      · simp [Prod.snd_sum]
  conv_lhs => rw [hdecomp]
  simp only [map_add, map_sum, map_smul, smul_eq_mul]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => mul_comm _ _

private lemma cliqueMarg_single
    [DecidableEq Ω]
    (G : FactorGraphProjection Ω X) (ω : Ω) (u : (k : Fin m) → X k → ℝ) :
    (∑ k : Fin m, ∑ x : X k, u k x * cliqueMarg G (singleWorld ω) k x) =
      cliquePayoff G u ω := by
  have h1 :
      (∑ k : Fin m, ∑ x : X k, u k x * cliqueMarg G (singleWorld ω) k x) =
      ∑ k : Fin m, ∑ x : X k, cliqueMarg G (singleWorld ω) k x * u k x := by
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => mul_comm _ _
  rw [h1, clique_adjoint_eq]
  simp [singleWorld]

/-- General strong duality for the mass-one signed-extension LP in `EReal`.
    Covers both finite optima and infeasible instances (`⊤ = ⊤`). -/
theorem theorem_9_2_strong_duality_ereal
    (G : FactorGraphProjection Ω X)
    (ν : (k : Fin m) → X k → ℝ) :
    contextualNegativityEReal G ν = contextualDualEReal G ν := by
  classical
  refine le_antisymm ?_ (contextual_weak_duality_ereal G ν)
  -- It suffices to show that every real strictly below the primal value is ≤ the dual value.
  suffices hstep : ∀ r : ℝ, (r : EReal) < contextualNegativityEReal G ν →
      (r : EReal) ≤ contextualDualEReal G ν by
    by_cases htop : contextualDualEReal G ν = ⊤
    · rw [htop]; exact le_top
    have hbot : contextualDualEReal G ν ≠ ⊥ := by
      intro h
      have h0 : (0 : EReal) ≤ ⊥ := h ▸ contextual_dual_nonneg G ν
      exact absurd h0 (by decide)
    let d : ℝ := (contextualDualEReal G ν).toReal
    have hd : contextualDualEReal G ν = (d : EReal) := (EReal.coe_toReal htop hbot).symm
    by_contra hlt
    have hgt : (d : EReal) < contextualNegativityEReal G ν := lt_of_not_ge (hd ▸ hlt)
    by_cases hptop : contextualNegativityEReal G ν = ⊤
    · have hle := hstep (d + 1) (hptop ▸ EReal.coe_lt_top (d + 1))
      rw [hd, EReal.coe_le_coe_iff] at hle
      linarith
    have hpbot : contextualNegativityEReal G ν ≠ ⊥ := by
      intro h
      rw [h] at hgt
      exact not_lt_bot hgt
    let a : ℝ := (contextualNegativityEReal G ν).toReal
    have hp : contextualNegativityEReal G ν = (a : EReal) := (EReal.coe_toReal hptop hpbot).symm
    rw [hp, EReal.coe_lt_coe_iff] at hgt
    have hle := hstep ((d + a) / 2) (by rw [hp, EReal.coe_lt_coe_iff]; linarith)
    rw [hd, EReal.coe_le_coe_iff] at hle
    linarith
  intro r hr
  let mapK : (Ω → ℝ) × (Ω → ℝ) × ℝ → ContextConeSpace m X :=
    fun q =>
      (∑ ω : Ω, (q.1 ω - q.2.1 ω),
       fun k x => cliqueMarg G (fun ω => q.1 ω - q.2.1 ω) k x,
       (∑ ω : Ω, q.2.1 ω) + q.2.2)
  let K : Set (ContextConeSpace m X) :=
    { p | ∃ (μp μm : Ω → ℝ) (s : ℝ),
      (∀ ω, 0 ≤ μp ω) ∧ (∀ ω, 0 ≤ μm ω) ∧ 0 ≤ s ∧ p = mapK (μp, μm, s) }
  have hK_zero : (0 : ContextConeSpace m X) ∈ K := by
    refine ⟨0, 0, 0, fun _ => le_rfl, fun _ => le_rfl, le_rfl, ?_⟩
    apply Prod.ext
    · simp [mapK]
    · apply Prod.ext
      · ext k x; simp [mapK, cliqueMarg]
      · simp [mapK]
  have hK_smul : ∀ {t : ℝ}, 0 ≤ t → ∀ {p : ContextConeSpace m X}, p ∈ K → t • p ∈ K := by
    rintro t ht _ ⟨μp, μm, s, hμp, hμm, hs, rfl⟩
    refine ⟨fun ω => t * μp ω, fun ω => t * μm ω, t * s,
      fun ω => mul_nonneg ht (hμp ω), fun ω => mul_nonneg ht (hμm ω), mul_nonneg ht hs, ?_⟩
    apply Prod.ext
    · simp [mapK, Finset.mul_sum, mul_sub]
    · apply Prod.ext
      · ext k x
        simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, mapK, cliqueMarg,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ => ?_
        split_ifs <;> ring
      · simp [mapK, Finset.mul_sum, mul_add]
  have hK_add : ∀ {p₁ p₂ : ContextConeSpace m X}, p₁ ∈ K → p₂ ∈ K → p₁ + p₂ ∈ K := by
    rintro _ _ ⟨μp₁, μm₁, s₁, hμp₁, hμm₁, hs₁, rfl⟩ ⟨μp₂, μm₂, s₂, hμp₂, hμm₂, hs₂, rfl⟩
    refine ⟨fun ω => μp₁ ω + μp₂ ω, fun ω => μm₁ ω + μm₂ ω, s₁ + s₂,
      fun ω => add_nonneg (hμp₁ ω) (hμp₂ ω), fun ω => add_nonneg (hμm₁ ω) (hμm₂ ω),
      add_nonneg hs₁ hs₂, ?_⟩
    apply Prod.ext
    · simp only [Prod.fst_add, mapK, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      ring
    · apply Prod.ext
      · ext k x
        simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, mapK, cliqueMarg,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ω _ => ?_
        split_ifs <;> ring
      · simp [mapK, Finset.sum_add_distrib]
        ring
  have hK_conv : Convex ℝ K := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb _
    exact hK_add (hK_smul ha hp₁) (hK_smul hb hp₂)
  have hmapK_cont : Continuous mapK := by
    refine Continuous.prod_mk ?_ (Continuous.prod_mk ?_ ?_)
    · exact continuous_finset_sum _ fun ω _ =>
        ((continuous_apply ω).comp continuous_fst).sub
          ((continuous_apply ω).comp (continuous_fst.comp continuous_snd))
    · refine continuous_pi fun k => continuous_pi fun x => ?_
      refine continuous_finset_sum _ fun ω _ => ?_
      by_cases hkx : G.proj k ω = x
      · simp only [hkx, ↓reduceIte]
        exact ((continuous_apply ω).comp continuous_fst).sub
          ((continuous_apply ω).comp (continuous_fst.comp continuous_snd))
      · simp only [hkx, ↓reduceIte]
        exact continuous_const
    · exact (continuous_finset_sum _ fun ω _ =>
        (continuous_apply ω).comp (continuous_fst.comp continuous_snd)).add
        (continuous_snd.comp continuous_snd)
  have hK_closed : IsClosed K := by
    refine IsSeqClosed.isClosed ?_
    intro seq q hseq htend
    choose μp μm s hμp hμm hs hseq_eq using hseq
    -- Extract uniform bounds on `|(seq j).1|` and `(seq j).2.2` from convergence.
    have h1 : Filter.Tendsto (fun j => (seq j).1) Filter.atTop (nhds q.1) :=
      (continuous_fst.tendsto q).comp htend
    have h2 : Filter.Tendsto (fun j => (seq j).2.2) Filter.atTop (nhds q.2.2) :=
      ((continuous_snd.comp continuous_snd).tendsto q).comp htend
    rw [Metric.tendsto_atTop] at h1 h2
    obtain ⟨N₁, hN₁⟩ := h1 1 zero_lt_one
    obtain ⟨N₂, hN₂⟩ := h2 1 zero_lt_one
    let N := max N₁ N₂
    let M1 : ℝ := max (|q.1| + 1)
      ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
        fun j => |(seq j).1|)
    let M2 : ℝ := max (max 0 (q.2.2 + 1))
      ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
        fun j => (seq j).2.2)
    have hM1_bound : ∀ j : ℕ, |(seq j).1| ≤ M1 := by
      intro j
      by_cases hj : j < N + 1
      · exact le_trans (Finset.le_sup' (fun j => |(seq j).1|) (Finset.mem_range.mpr hj))
          (le_max_right _ _)
      · have hjN : N₁ ≤ j := le_trans (le_max_left N₁ N₂) (by omega)
        have hdist : |(seq j).1 - q.1| < 1 := by simpa [Real.dist_eq] using hN₁ j hjN
        have habs : |(seq j).1| ≤ |q.1| + 1 := by
          have := abs_sub_abs_le_abs_sub (seq j).1 q.1
          linarith
        exact le_trans habs (le_max_left _ _)
    have hM2_bound : ∀ j : ℕ, (seq j).2.2 ≤ M2 := by
      intro j
      by_cases hj : j < N + 1
      · exact le_trans (Finset.le_sup' (fun j => (seq j).2.2) (Finset.mem_range.mpr hj))
          (le_max_right _ _)
      · have hjN : N₂ ≤ j := le_trans (le_max_right N₁ N₂) (by omega)
        have hdist : |(seq j).2.2 - q.2.2| < 1 := by simpa [Real.dist_eq] using hN₂ j hjN
        have hle : (seq j).2.2 ≤ q.2.2 + 1 := by linarith [(abs_lt.mp hdist).2]
        exact le_trans hle (le_trans (le_max_right _ _) (le_max_left _ _))
    let box : Set ((Ω → ℝ) × (Ω → ℝ) × ℝ) :=
      (Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) (M1 + M2)) ×ˢ
      ((Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) M2) ×ˢ Set.Icc (0 : ℝ) M2)
    have hbox_compact : IsCompact box :=
      (isCompact_univ_pi fun _ => isCompact_Icc).prod
        ((isCompact_univ_pi fun _ => isCompact_Icc).prod isCompact_Icc)
    have hmem_box : ∀ j : ℕ, (μp j, μm j, s j) ∈ box := by
      intro j
      have hseq2 : (seq j).2.2 = (∑ ω : Ω, μm j ω) + s j := by
        simpa [mapK] using congrArg (fun p : ContextConeSpace m X => p.2.2) (hseq_eq j)
      have hseq1 : (seq j).1 = ∑ ω : Ω, (μp j ω - μm j ω) := by
        simpa [mapK] using congrArg Prod.fst (hseq_eq j)
      have hsum_μm_nonneg : 0 ≤ ∑ ω : Ω, μm j ω :=
        Finset.sum_nonneg fun ω _ => hμm j ω
      have hsum_μm_le : (∑ ω : Ω, μm j ω) ≤ M2 := by
        have := hM2_bound j
        linarith [hs j]
      have hs_le : s j ≤ M2 := by
        have := hM2_bound j
        linarith
      have hsum_μp_le : (∑ ω : Ω, μp j ω) ≤ M1 + M2 := by
        have h1_le : (seq j).1 ≤ M1 := le_trans (le_abs_self _) (hM1_bound j)
        rw [Finset.sum_sub_distrib] at hseq1
        linarith
      refine ⟨fun ω _ => ⟨hμp j ω, ?_⟩, ⟨fun ω _ => ⟨hμm j ω, ?_⟩, ⟨hs j, hs_le⟩⟩⟩
      · exact le_trans (Finset.single_le_sum (fun ω' _ => hμp j ω') (Finset.mem_univ ω)) hsum_μp_le
      · exact le_trans (Finset.single_le_sum (fun ω' _ => hμm j ω') (Finset.mem_univ ω)) hsum_μm_le
    obtain ⟨⟨μp_lim, μm_lim, s_lim⟩, hlim_mem, φ, hφ_mono, hφ_tend⟩ :=
      hbox_compact.tendsto_subseq hmem_box
    have hmap_tend : Filter.Tendsto (fun j => mapK (μp (φ j), μm (φ j), s (φ j)))
        Filter.atTop (nhds (mapK (μp_lim, μm_lim, s_lim))) :=
      (hmapK_cont.tendsto _).comp hφ_tend
    have hseq_sub : Filter.Tendsto (fun j => seq (φ j)) Filter.atTop (nhds q) :=
      htend.comp hφ_mono.tendsto_atTop
    have heq_sub : (fun j => seq (φ j)) = (fun j => mapK (μp (φ j), μm (φ j), s (φ j))) :=
      funext fun j => hseq_eq (φ j)
    rw [heq_sub] at hseq_sub
    have hq_eq : q = mapK (μp_lim, μm_lim, s_lim) := tendsto_nhds_unique hseq_sub hmap_tend
    exact ⟨μp_lim, μm_lim, s_lim,
      fun ω => (hlim_mem.1 ω trivial).1,
      fun ω => (hlim_mem.2.1 ω trivial).1,
      hlim_mem.2.2.1, hq_eq⟩
  have hnot_mem : ((1, ν, r) : ContextConeSpace m X) ∉ K := by
    rintro ⟨μp, μm, s, hμp, hμm, hs, heq⟩
    let μ : Ω → ℝ := fun ω => μp ω - μm ω
    have hmass : ∑ ω : Ω, μ ω = 1 := (congrArg Prod.fst heq).symm
    have hext : ∀ k x, cliqueMarg G μ k x = ν k x := fun k x =>
      (congrFun (congrFun (congrArg (fun p : ContextConeSpace m X => p.2.1) heq) k) x).symm
    have hr_eq : (∑ ω : Ω, μm ω) + s = r :=
      (congrArg (fun p : ContextConeSpace m X => p.2.2) heq).symm
    have hneg_le : (∑ ω : Ω, max 0 (-μ ω)) ≤ r := by
      have hterm : ∀ ω : Ω, max 0 (-μ ω) ≤ μm ω := by
        intro ω
        have hp_nonneg := hμp ω
        have hm_nonneg := hμm ω
        exact max_le hm_nonneg (by dsimp [μ]; linarith)
      have hsum : (∑ ω : Ω, max 0 (-μ ω)) ≤ ∑ ω : Ω, μm ω :=
        Finset.sum_le_sum fun ω _ => hterm ω
      linarith
    have hprimal_le : contextualNegativityEReal G ν ≤ (r : EReal) :=
      le_trans (sInf_le ⟨μ, hmass, hext, rfl⟩) (EReal.coe_le_coe_iff.mpr hneg_le)
    exact (lt_of_lt_of_le hr hprimal_le).false
  obtain ⟨f, c, hfc_lt, hfK_gt⟩ :=
    geometric_hahn_banach_point_closed hK_conv hK_closed hnot_mem
  have hc_neg : c < 0 := by
    have h0 := hfK_gt 0 hK_zero
    simpa using h0
  have hf_cone_nonneg : ∀ p ∈ K, 0 ≤ f p := by
    intro p hp
    by_contra hneg
    push_neg at hneg
    let t : ℝ := (c - 1) / f p
    have ht_pos : 0 < t := div_pos_of_neg_of_neg (by linarith) hneg
    have htp : t • p ∈ K := hK_smul ht_pos.le hp
    have hgt := hfK_gt (t • p) htp
    have hval : f (t • p) = c - 1 := by
      rw [map_smul, smul_eq_mul]
      dsimp [t]
      field_simp [ne_of_lt hneg]
    linarith
  let y0 : ℝ := f (1, 0, 0)
  let u : (k : Fin m) → X k → ℝ := fun k x => f (0, singleClique k x, 0)
  let α : ℝ := f (0, 0, 1)
  have hα_nonneg : 0 ≤ α := by
    have hmem : ((0, 0, 1) : ContextConeSpace m X) ∈ K := by
      refine ⟨0, 0, 1, fun _ => le_rfl, fun _ => le_rfl, zero_le_one, ?_⟩
      apply Prod.ext
      · simp [mapK]
      · apply Prod.ext
        · ext k x; simp [mapK, cliqueMarg]
        · simp [mapK]
    exact hf_cone_nonneg _ hmem
  have hpayoff_bounds : ∀ ω : Ω,
      0 ≤ contextualPayoff G y0 u ω ∧ contextualPayoff G y0 u ω ≤ α := by
    intro ω
    have hpos_mem : mapK (singleWorld ω, 0, 0) ∈ K :=
      ⟨singleWorld ω, 0, 0,
        fun ω' => by dsimp [singleWorld]; split_ifs <;> norm_num,
        fun _ => le_rfl, le_rfl, rfl⟩
    have hneg_mem : mapK (0, singleWorld ω, 0) ∈ K :=
      ⟨0, singleWorld ω, 0,
        fun _ => le_rfl,
        fun ω' => by dsimp [singleWorld]; split_ifs <;> norm_num,
        le_rfl, rfl⟩
    have hpos_ge := hf_cone_nonneg _ hpos_mem
    have hneg_ge := hf_cone_nonneg _ hneg_mem
    have hpos_eval : f (mapK (singleWorld ω, 0, 0)) = contextualPayoff G y0 u ω := by
      dsimp [mapK]
      rw [clm_contextCone_apply]
      have h1 : (∑ ω' : Ω, (singleWorld ω ω' - 0)) = 1 := by
        simp [singleWorld]
      have h2 : ∀ k x, cliqueMarg G (fun ω' => singleWorld ω ω' - 0) k x =
          cliqueMarg G (singleWorld ω) k x := by
        intro k x; simp [cliqueMarg]
      rw [h1, one_mul]
      simp_rw [h2]
      change y0 + (∑ k : Fin m, ∑ x : X k, u k x * cliqueMarg G (singleWorld ω) k x) +
        (∑ _ : Ω, (0 : ℝ) + 0) * α = contextualPayoff G y0 u ω
      rw [cliqueMarg_single]
      simp [contextualPayoff]
    have hneg_eval : f (mapK (0, singleWorld ω, 0)) = -contextualPayoff G y0 u ω + α := by
      dsimp [mapK]
      rw [clm_contextCone_apply]
      have h1 : (∑ ω' : Ω, (0 - singleWorld ω ω')) = -1 := by
        simp [singleWorld]
      have h3 : (∑ ω' : Ω, singleWorld ω ω') + 0 = 1 := by
        simp [singleWorld]
      have h2 : (∑ k : Fin m, ∑ x : X k,
          u k x * cliqueMarg G (fun ω' => 0 - singleWorld ω ω') k x) =
          -cliquePayoff G u ω := by
        have hmarg : ∀ k x,
            cliqueMarg G (fun ω' => 0 - singleWorld ω ω') k x =
            -cliqueMarg G (singleWorld ω) k x := by
          intro k x
          simp only [cliqueMarg, zero_sub, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun ω' _ => ?_
          split_ifs <;> ring
        simp only [hmarg, mul_neg, Finset.sum_neg_distrib]
        rw [cliqueMarg_single]
      rw [h1, h3]
      change (-1) * y0 +
        (∑ k : Fin m, ∑ x : X k,
          u k x * cliqueMarg G (fun ω' => 0 - singleWorld ω ω') k x) +
        1 * α = -contextualPayoff G y0 u ω + α
      rw [h2]
      simp [contextualPayoff]
      ring
    rw [hpos_eval] at hpos_ge
    rw [hneg_eval] at hneg_ge
    exact ⟨hpos_ge, by linarith⟩
  have hprice_lt : contextualPrice ν y0 u + r * α < 0 := by
    have heval := clm_contextCone_apply f 1 ν r
    have hprice_eq : f (1, ν, r) = contextualPrice ν y0 u + r * α := by
      rw [heval]
      simp [contextualPrice, y0, u, α]
    linarith
  rcases eq_or_lt_of_le hα_nonneg with hα_zero | hα_pos
  · have hzero : ∀ ω, contextualPayoff G y0 u ω = 0 := fun ω =>
      le_antisymm (hα_zero ▸ (hpayoff_bounds ω).2) (hpayoff_bounds ω).1
    have hprice_neg : contextualPrice ν y0 u < 0 := by
      rw [← hα_zero, mul_zero, add_zero] at hprice_lt
      exact hprice_lt
    have htop := (contextual_farkas_ray_value G ν y0 u hzero hprice_neg).1
    rw [htop]
    exact le_top
  · let cash' : ℝ := y0 / α
    let u' : (k : Fin m) → X k → ℝ := fun k x => u k x / α
    have hpayoff' : ∀ ω : Ω, 0 ≤ contextualPayoff G cash' u' ω ∧
        contextualPayoff G cash' u' ω ≤ 1 := by
      intro ω
      have heq : contextualPayoff G cash' u' ω = contextualPayoff G y0 u ω / α := by
        simp [cash', u', contextualPayoff, cliquePayoff, div_eq_mul_inv,
          Finset.sum_mul, add_mul]
      rw [heq]
      exact ⟨div_nonneg (hpayoff_bounds ω).1 hα_pos.le,
        (div_le_one hα_pos).mpr (hpayoff_bounds ω).2⟩
    have hprice' : r ≤ -contextualPrice ν cash' u' := by
      have heq : contextualPrice ν cash' u' = contextualPrice ν y0 u / α := by
        simp only [cash', u', contextualPrice, div_eq_mul_inv, Finset.sum_mul, add_mul]
        congr 1
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => by ring
      rw [heq, ← neg_div, le_div_iff₀ hα_pos]
      linarith
    exact le_trans (EReal.coe_le_coe_iff.mpr hprice')
      (le_sSup ⟨cash', u', hpayoff', rfl⟩)

/-- Local separator-message reparameterization of clique potentials `ψ`:
    each edge `e : E` adds `msgL e` to clique `left e` and subtracts `msgR e`
    from clique `right e`, where both views agree on every global world `ω`. -/
def reparamPotential
    {E : Type*} [Fintype E]
    (ψ : (k : Fin m) → X k → ℝ)
    (left right : E → Fin m)
    (msgL : (e : E) → X (left e) → ℝ)
    (msgR : (e : E) → X (right e) → ℝ)
    (k : Fin m) (x : X k) : ℝ :=
  ψ k x +
    (∑ e : E, if h : left e = k then msgL e (h ▸ x) else 0) -
    (∑ e : E, if h : right e = k then msgR e (h ▸ x) else 0)

omit [Fintype Ω] [∀ k, Fintype (X k)] [∀ k, DecidableEq (X k)] in
/-- Separator messages telescope identically to zero on every global world `ω`. -/
theorem pricing_bound_reparam_exact
    {E : Type*} [Fintype E]
    (G : FactorGraphProjection Ω X)
    (ψ : (k : Fin m) → X k → ℝ)
    (left right : E → Fin m)
    (msgL : (e : E) → X (left e) → ℝ)
    (msgR : (e : E) → X (right e) → ℝ)
    (h_agree : ∀ (e : E) (ω : Ω), msgL e (G.proj (left e) ω) = msgR e (G.proj (right e) ω))
    (ω : Ω) :
    cliquePayoff G (reparamPotential ψ left right msgL msgR) ω = cliquePayoff G ψ ω := by
  simp only [cliquePayoff, reparamPotential, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hL :
      (∑ k : Fin m, ∑ e : E, if h : left e = k then msgL e (h ▸ G.proj k ω) else 0) =
      ∑ e : E, msgL e (G.proj (left e) ω) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_eq_single (left e)]
    · simp
    · intro k _ hne
      simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hR :
      (∑ k : Fin m, ∑ e : E, if h : right e = k then msgR e (h ▸ G.proj k ω) else 0) =
      ∑ e : E, msgR e (G.proj (right e) ω) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_eq_single (right e)]
    · simp
    · intro k _ hne
      simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hL, hR]
  have heq : (∑ e : E, msgL e (G.proj (left e) ω)) = ∑ e : E, msgR e (G.proj (right e) ω) :=
    Finset.sum_congr rfl fun e _ => h_agree e ω
  linarith

omit [Fintype Ω] [∀ k, Fintype (X k)] [∀ k, DecidableEq (X k)] in
/-- Soundness of dual-decomposition `PricingBound`: the sum of local clique lower bounds
    on any valid separator-message reparameterization lower-bounds the global payoff in every world. -/
theorem pricing_bound_sound
    {E : Type*} [Fintype E]
    (G : FactorGraphProjection Ω X)
    (ψ : (k : Fin m) → X k → ℝ)
    (left right : E → Fin m)
    (msgL : (e : E) → X (left e) → ℝ)
    (msgR : (e : E) → X (right e) → ℝ)
    (h_agree : ∀ (e : E) (ω : Ω), msgL e (G.proj (left e) ω) = msgR e (G.proj (right e) ω))
    (cliqueLB : Fin m → ℝ)
    (h_clique : ∀ k x, cliqueLB k ≤ reparamPotential ψ left right msgL msgR k x)
    (ω : Ω) :
    (∑ k : Fin m, cliqueLB k) ≤ cliquePayoff G ψ ω := by
  rw [← pricing_bound_reparam_exact G ψ left right msgL msgR h_agree ω]
  exact Finset.sum_le_sum fun k _ => h_clique k (G.proj k ω)

omit [Fintype Ω] [∀ k, DecidableEq (X k)] in
/-- Any certified payoff lower bound above purchase price establishes profit in every world. -/
theorem corollary_9_4_anytime_soundness
    (G : FactorGraphProjection Ω X)
    (ν : (k : Fin m) → X k → ℝ)
    (cash : ℝ) (u : (k : Fin m) → X k → ℝ)
    (v_LB : ℝ)
    (h_lb : ∀ ω : Ω, v_LB ≤ contextualPayoff G cash u ω)
    (h_pos : 0 < v_LB - contextualPrice ν cash u) :
    ∀ ω : Ω, 0 < contextualPayoff G cash u ω - contextualPrice ν cash u := by
  intro ω
  linarith [h_lb ω]

end Contextual

end SemArb
