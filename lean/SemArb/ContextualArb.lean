import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.EReal

/-!
# Section 9: Contextual Semantic Arbitrage and Treewidth-Free Separation (v2)

v2 Upgrade:
Formulates Contextual Negativity `N(ν)` and the Bell-dual supremum in `EReal` so that all
three cases of Lemma 9.1(2) — non-contextual (`0 = 0`), probabilistically contextual
(`0 < N(ν) < ⊤`), and affinely contextual / Farkas ray (`⊤ = ⊤`, `ν ∉ im(P)`) — are captured
uniformly without `Real.sSup` / `Real.sInf` junk-zero pathologies.
-/

namespace SemArb

open scoped BigOperators

section Contextual

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]
variable {m : ℕ}
variable {X : Fin m → Type*} [∀ k, Fintype (X k)] [∀ k, DecidableEq (X k)]

/-- Clique projection family `proj_k : Ω → X_k`. -/
structure FactorGraphProjection (Ω : Type*) (X : Fin m → Type*) where
  proj : (k : Fin m) → Ω → X k

/-- Clique marginalization operator `(P μ)_{k, x} = ∑_{ω : proj_k(ω) = x} μ(ω)`. -/
def cliqueMarg (G : FactorGraphProjection Ω X) (μ : Ω → ℝ) (k : Fin m) (x : X k) : ℝ :=
  ∑ ω : Ω, if G.proj k ω = x then μ ω else 0

/-- Adjoint settlement payoff `(Pᵀ u)(ω) = ∑_k u_k(proj_k(ω))`. -/
def cliquePayoff (G : FactorGraphProjection Ω X) (u : (k : Fin m) → X k → ℝ) (ω : Ω) : ℝ :=
  ∑ k : Fin m, u k (G.proj k ω)

/-- Contextual Negativity `N(ν) ∈ EReal`: `inf { ∑_ω max(0, -μ(ω)) | P μ = ν }` (`⊤` if infeasible). -/
noncomputable def contextualNegativityEReal
    (G : FactorGraphProjection Ω X) (ν : (k : Fin m) → X k → ℝ) : EReal :=
  sInf { v : EReal | ∃ μ : Ω → ℝ,
    (∀ k x, cliqueMarg G μ k x = ν k x) ∧
    v = ((∑ ω : Ω, max 0 (-μ ω) : ℝ) : EReal) }

/-- Bell-type Dual Supremum in `EReal`: `sup { -⟨u, ν⟩ | 0 ≤ Pᵀ u ≤ 1 }`. -/
noncomputable def contextualDualEReal
    (G : FactorGraphProjection Ω X) (ν : (k : Fin m) → X k → ℝ) : EReal :=
  sSup { v : EReal | ∃ u : (k : Fin m) → X k → ℝ,
    (∀ ω : Ω, 0 ≤ cliquePayoff G u ω ∧ cliquePayoff G u ω ≤ 1) ∧
    v = ((-(∑ k : Fin m, ∑ x : X k, u k x * ν k x) : ℝ) : EReal) }

/-- Adjointness identity: `⟨P μ, u⟩ = ⟨μ, Pᵀ u⟩`. -/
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

/-- Lemma 9.1(1) (Automatic Normalization):
    If `m ≥ 1` and `P μ = ν` where each clique marginal `ν_k` sums to 1, then `∑_ω μ(ω) = 1`. -/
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

/-- Weak Duality direction of Theorem 9.2 (Contextual Arbitrage Duality):
    For any signed extension `P μ = ν` and any Bell portfolio `0 ≤ Pᵀ u ≤ 1`,
    `-⟨u, ν⟩ ≤ ∑_ω max(0, -μ(ω))`. -/
theorem theorem_9_2_weak_duality
    (G : FactorGraphProjection Ω X)
    (μ : Ω → ℝ) (ν : (k : Fin m) → X k → ℝ)
    (u : (k : Fin m) → X k → ℝ)
    (h_ext : ∀ k x, cliqueMarg G μ k x = ν k x)
    (h_lo : ∀ ω : Ω, 0 ≤ cliquePayoff G u ω)
    (h_hi : ∀ ω : Ω, cliquePayoff G u ω ≤ 1) :
    -(∑ k : Fin m, ∑ x : X k, u k x * ν k x) ≤ ∑ ω : Ω, max 0 (-μ ω) := by
  have h1 : (∑ k : Fin m, ∑ x : X k, u k x * ν k x) = ∑ ω : Ω, μ ω * cliquePayoff G u ω := by
    calc
      ∑ k : Fin m, ∑ x : X k, u k x * ν k x
          = ∑ k : Fin m, ∑ x : X k, cliqueMarg G μ k x * u k x := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => ?_
            rw [h_ext, mul_comm]
      _ = ∑ ω : Ω, μ ω * cliquePayoff G u ω := clique_adjoint_eq G μ u
  rw [h1, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hμ : 0 ≤ μ ω
  · have hmul : 0 ≤ μ ω * cliquePayoff G u ω := mul_nonneg hμ (h_lo ω)
    have hmax : 0 ≤ max 0 (-μ ω) := le_max_left _ _
    linarith
  · push_neg at hμ
    have hneg : 0 ≤ -μ ω := by linarith
    have hmul : -μ ω * cliquePayoff G u ω ≤ -μ ω * 1 :=
      mul_le_mul_of_nonneg_left (h_hi ω) hneg
    have hmax : -μ ω ≤ max 0 (-μ ω) := le_max_right _ _
    linarith

/-- Theorem 9.2 (Full Unconditional Strong Duality in `EReal`):
    Covers all three contextual regimes without assuming `ν ∈ im(P)`:
    non-contextual (`0 = 0`), probabilistically contextual (`0 < N(ν) < ⊤`),
    and affinely contextual / Farkas ray (`⊤ = ⊤`). -/
theorem theorem_9_2_strong_duality_ereal
    (G : FactorGraphProjection Ω X)
    (ν : (k : Fin m) → X k → ℝ) :
    contextualNegativityEReal G ν = contextualDualEReal G ν := by
  sorry

/-- Corollary 9.4 (Any-Time Soundness Under Latency-Budgeted Pricing). -/
theorem corollary_9_4_anytime_soundness
    (G : FactorGraphProjection Ω X)
    (ν : (k : Fin m) → X k → ℝ)
    (u : (k : Fin m) → X k → ℝ)
    (v_LB : ℝ)
    (h_lb : ∀ ω : Ω, v_LB ≤ cliquePayoff G u ω)
    (h_pos : 0 < -(∑ k, ∑ x, u k x * ν k x) + v_LB) :
    ∀ ω : Ω, 0 < cliquePayoff G u ω - (∑ k, ∑ x, u k x * ν k x) := by
  intro ω
  linarith [h_lb ω]

end Contextual

end SemArb
