import SemArb.World.RealGrowthCertificates

/-!
# Projected growth certificates with executable log intervals

The rational endpoints are supplied by the refined logarithm evaluator. They need not equal the
unreduced series endpoints. A lifted LP describes a real credal domain; probability coordinates
are its declared projection, and the remaining coordinates have no outcome interpretation.
-/

set_option autoImplicit false

namespace SemArb.World.GrowthCertificate

open scoped BigOperators
open LinearCertificates PortfolioCertificates RealGrowthCertificates

def projectedCredal {n : ℕ} {I V : Type*} [Fintype V]
    (A : I → V → ℚ) (b : I → ℚ) (projection : Fin n → V → ℚ) : Set (Fin n → ℝ) :=
  {p | RealProbability p ∧ ∃ x : V → ℝ,
    RealPrimalFeasible A b x ∧ ∀ w, realRow projection x w = p w}

/-- Candidate utility lower bound using any certified rational logarithm endpoints. -/
theorem projected_lower_of_enclosures
    {n : ℕ} {I V : Type*} [Fintype I] [Fintype V]
    (A : I → V → ℚ) (b dual : I → ℚ) (projection : Fin n → V → ℚ)
    (wealth continuation lower : Fin n → ℚ)
    (hlog : ∀ w, (lower w : ℝ) ≤ Real.log (wealth w : ℝ))
    (hdual : DualFeasible A (columnValue projection (fun w => lower w + continuation w)) dual) :
    ∀ p ∈ projectedCredal A b projection,
      (dot dual b : ℝ) ≤ jointLogReal p wealth continuation := by
  intro p hp
  obtain ⟨hprob, x, hx, hproj⟩ := hp
  let value : Fin n → ℚ := fun w => lower w + continuation w
  have hweak := real_weak_duality A b dual (columnValue projection value) x hx hdual
  have hobj : (∑ v, x v * (columnValue projection value v : ℝ)) =
      ∑ w, p w * (value w : ℝ) := by
    calc
      _ = ∑ v, (columnValue projection value v : ℝ) * x v := by
        apply Finset.sum_congr rfl; intro v _; ring
      _ = ∑ w, (value w : ℝ) * realRow projection x w :=
        (real_transpose_identity projection value x).symm
      _ = _ := by
        apply Finset.sum_congr rfl; intro w _; rw [hproj w]; ring
  rw [hobj] at hweak
  apply le_trans hweak
  unfold jointLogReal
  apply Finset.sum_le_sum
  intro w _
  apply mul_le_mul_of_nonneg_left _ (hprob.1 w)
  change ((lower w + continuation w : ℚ) : ℝ) ≤ _
  push_cast
  linarith [hlog w]

def tangentEnvelope {Ω : Type*} [Fintype Ω]
    (law reference wealth continuation upper : Ω → ℚ) : ℚ :=
  ∑ w, law w * (upper w + (wealth w - reference w) / reference w + continuation w)

theorem tangent_of_enclosures {Ω : Type*} [Fintype Ω]
    (law reference wealth continuation upper : Ω → ℚ)
    (hlaw : ∀ w, 0 ≤ law w) (href : ∀ w, 0 < reference w)
    (hwealth : ∀ w, 0 < wealth w)
    (hupper : ∀ w, Real.log (reference w : ℝ) ≤ (upper w : ℝ)) :
    jointLogUtility law wealth continuation ≤
      (tangentEnvelope law reference wealth continuation upper : ℝ) := by
  unfold jointLogUtility tangentEnvelope
  push_cast
  apply Finset.sum_le_sum
  intro w _
  apply mul_le_mul_of_nonneg_left
  · have ht := log_tangent_upper (wealth w) (reference w) (hwealth w) (href w)
    push_cast at ht
    linarith [hupper w]
  · exact_mod_cast hlaw w

theorem tangent_affine_identity {Ω J : Type*} [Fintype Ω] [Fintype J]
    (law reference base continuation upper : Ω → ℚ) (exposure : Ω → J → ℚ)
    (quantity : J → ℚ) :
    tangentEnvelope law reference (affineWealth base exposure quantity) continuation upper =
      tangentEnvelope law reference base continuation upper +
        dot (logTangentCoefficients law reference exposure) quantity := by
  unfold tangentEnvelope affineWealth logTangentCoefficients dot
  have hpoint : ∀ w,
      law w * (upper w + (base w + ∑ j, exposure w j * quantity j - reference w) /
        reference w + continuation w) =
      law w * (upper w + (base w - reference w) / reference w + continuation w) +
        ∑ j, (law w * exposure w j / reference w) * quantity j := by
    intro w
    rw [show base w + ∑ j, exposure w j * quantity j - reference w =
      (base w - reference w) + ∑ j, exposure w j * quantity j by ring, add_div,
      Finset.sum_div]
    have hsum : (∑ j, law w * exposure w j / reference w * quantity j) =
        law w * ∑ j, exposure w j * quantity j / reference w := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hsum]
    ring
  simp_rw [hpoint, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_mul]

/-- Any feasible portfolio has utility below the recomputed rational tangent/dual bound. -/
theorem portfolio_upper_of_enclosures {Ω I J : Type*}
    [Fintype Ω] [Fintype I] [Fintype J]
    (law reference base continuation upper : Ω → ℚ) (exposure : Ω → J → ℚ)
    (A : I → J → ℚ) (b dual : I → ℚ)
    (hlaw : ∀ w, 0 ≤ law w) (href : ∀ w, 0 < reference w)
    (hupper : ∀ w, Real.log (reference w : ℝ) ≤ (upper w : ℝ))
    (hdual : DualFeasible A (fun j => -logTangentCoefficients law reference exposure j) dual)
    (quantity : J → ℚ) (hquantity : PrimalFeasible A b quantity)
    (hwealth : ∀ w, 0 < affineWealth base exposure quantity w) :
    jointLogUtility law (affineWealth base exposure quantity) continuation ≤
      ((tangentEnvelope law reference base continuation upper - dot dual b : ℚ) : ℝ) := by
  have ht := tangent_of_enclosures law reference (affineWealth base exposure quantity)
    continuation upper hlaw href hwealth hupper
  rw [tangent_affine_identity] at ht
  have hd := weak_duality A b dual
    (fun j => -logTangentCoefficients law reference exposure j) quantity hquantity hdual
  have hneg : dot (fun j => -logTangentCoefficients law reference exposure j) quantity =
      -dot (logTangentCoefficients law reference exposure) quantity := by
    simp [dot, Finset.sum_neg_distrib]
  rw [hneg] at hd
  have hbound : tangentEnvelope law reference base continuation upper +
      dot (logTangentCoefficients law reference exposure) quantity ≤
      tangentEnvelope law reference base continuation upper - dot dual b := by linarith
  exact le_trans ht (by exact_mod_cast hbound)

/-- The executable static certificate's two-sided economic contract. Every real projected law is
covered below; the upper certificate uses witnessed members of that same declared domain. -/
theorem projected_epsilon_certificate
    {n : ℕ} {I J H V Θ : Type*}
    [Fintype I] [Fintype J] [Fintype H] [Fintype V] [Fintype Θ] [Nonempty Θ]
    (probA : H → V → ℚ) (probB probabilityDual : H → ℚ) (projection : Fin n → V → ℚ)
    (A : I → J → ℚ) (b portfolioDual : I → ℚ)
    (base continuation reference candidateLower referenceUpper : Fin n → ℚ)
    (exposure : Fin n → J → ℚ) (candidate : J → ℚ)
    (laws : Θ → DiscreteLaw n) (mix : Θ → ℚ) (epsilon : ℚ)
    (hcandidate : PrimalFeasible A b candidate)
    (hcandidateWealth : ∀ w, 0 < affineWealth base exposure candidate w)
    (hcandidateLog : ∀ w, (candidateLower w : ℝ) ≤
      Real.log (affineWealth base exposure candidate w : ℝ))
    (hprobDual : DualFeasible probA
      (columnValue projection (fun w => candidateLower w + continuation w)) probabilityDual)
    (hmember : ∀ θ, realLaw (laws θ) ∈ projectedCredal probA probB projection)
    (hm : ∀ θ, 0 ≤ mix θ) (hms : ∑ θ, mix θ = 1)
    (href : ∀ w, 0 < reference w)
    (hrefLog : ∀ w, Real.log (reference w : ℝ) ≤ (referenceUpper w : ℝ))
    (hportfolioDual : DualFeasible A
      (fun j => -logTangentCoefficients (mixtureLaw (fun θ => (laws θ).prob) mix) reference exposure j)
      portfolioDual)
    (hgap : tangentEnvelope (mixtureLaw (fun θ => (laws θ).prob) mix)
      reference base continuation referenceUpper - dot portfolioDual b -
      dot probabilityDual probB ≤ epsilon) :
    PrimalFeasible A b candidate ∧
    (∀ w, 0 < affineWealth base exposure candidate w) ∧
    (∀ p ∈ projectedCredal probA probB projection,
      (dot probabilityDual probB : ℝ) ≤ jointLogReal p (affineWealth base exposure candidate) continuation) ∧
    ∀ quantity : J → ℚ, PrimalFeasible A b quantity →
      (∀ w, 0 < affineWealth base exposure quantity w) →
      ∀ guarantee : ℝ,
        (∀ p ∈ projectedCredal probA probB projection,
          guarantee ≤ jointLogReal p (affineWealth base exposure quantity) continuation) →
        guarantee ≤ (dot probabilityDual probB : ℝ) + (epsilon : ℝ) := by
  refine ⟨hcandidate, hcandidateWealth,
    projected_lower_of_enclosures probA probB probabilityDual projection _ continuation
      candidateLower hcandidateLog hprobDual, ?_⟩
  intro quantity hquantity hwealth guarantee hguarantee
  have hmix := real_guaranteed_le_adverse_mixture _ laws mix _ continuation guarantee
    hmember hm hms hguarantee
  have hupper := portfolio_upper_of_enclosures
    (mixtureLaw (fun θ => (laws θ).prob) mix) reference base continuation referenceUpper
    exposure A b portfolioDual
    (mixtureLaw_nonneg _ mix hm (fun θ => (laws θ).nonneg)) href hrefLog hportfolioDual
    quantity hquantity hwealth
  have hgapR : (tangentEnvelope (mixtureLaw (fun θ => (laws θ).prob) mix)
      reference base continuation referenceUpper : ℝ) - (dot portfolioDual b : ℝ) -
      (dot probabilityDual probB : ℝ) ≤ (epsilon : ℝ) := by exact_mod_cast hgap
  push_cast at hupper
  linarith

end SemArb.World.GrowthCertificate
