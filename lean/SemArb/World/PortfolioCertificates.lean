import SemArb.World.Statement
import SemArb.World.PayoffCertificates
import SemArb.World.LinearCertificates
import SemArb.World.LogGrowthBounds
import SemArb.World.CredalConditioning
import SemArb.World.ContinuationReserve
import SemArb.World.FeeAccumulator
import SemArb.World.BinaryFeeBounds

/-!
# Portfolio certificates in the canonical world model

This is the entry point for the mathematical foundation corpus. It binds finite payoff geometry
to `CertifiedFloorAt`, retains `DiscreteLaw` for probability, and derives a rational LP certificate
for an upper bound on the *nonlinear* joint log-growth objective. The nonlinear objective remains
the objective: a tangent is a certified upper bound, never a replacement objective for sizing.

An adverse mixture mixes whole joint laws. Its expectation upper-bounds their minimum; it does
not replace the structural world set, impose independence, or average the text of competing
contract interpretations. Positive wealth, complete payoff coverage, and the feasible trading
set remain explicit inputs to the respective theorems.
-/

set_option autoImplicit false

namespace SemArb.World.PortfolioCertificates

open scoped BigOperators
open LinearCertificates PayoffCertificates

/-- A covered payoff representation and vertex/ray checks establish the desk's time-scoped
cash-floor judgment, after subtracting the actual certified acquisition cost. -/
theorem generated_payoff_certifies_floor
    {I V R : Type*} [Fintype I] [Fintype V] [Fintype R]
    (view : View) (asOf : Option (Instant .utc)) (constraints : List Constraint)
    (inventory : I → ℚ) (vertex : V → I → ℚ) (ray : R → I → ℚ)
    (payout : History → I → ℚ) (lower cost : ℚ)
    (hworld : ∃ h, h ∈ admittedByAt view asOf constraints)
    (hcover : ∀ h, h ∈ admittedByAt view asOf constraints →
      ∃ (weight : V → ℚ) (scale : R → ℚ),
        (∀ v, 0 ≤ weight v) ∧ (∑ v, weight v = 1) ∧ (∀ r, 0 ≤ scale r) ∧
        payout h = generatedPayoff vertex ray weight scale)
    (hv : ∀ v, lower ≤ portfolioPayoff inventory (vertex v))
    (hr : ∀ r, 0 ≤ portfolioPayoff inventory (ray r)) :
    CertifiedFloorAt view asOf constraints
      (fun h => portfolioPayoff inventory (payout h) - cost) (lower - cost) := by
  refine ⟨hworld, ?_⟩
  intro h hh
  have hpay := world_payoff_lower_bound inventory vertex ray payout
    (fun h => h ∈ admittedByAt view asOf constraints) lower hcover hv hr h hh
  linarith

/-- The log interval evaluates a normalized canonical law without any marginal-independence step. -/
theorem discrete_joint_log_bounds {n : ℕ} (law : DiscreteLaw n)
    (wealth continuation : Fin n → ℚ) (order : Fin n → ℕ)
    (hwealth : ∀ w, 0 < wealth w) :
    (jointLogLower law.prob wealth continuation order : ℝ) ≤
      jointLogUtility law.prob wealth continuation ∧
    jointLogUtility law.prob wealth continuation ≤
      (jointLogUpper law.prob wealth continuation order : ℝ) :=
  jointLog_encloses law.prob wealth continuation order law.nonneg hwealth

/-- A dual for minimizing the negated tangent objective gives a global log-growth upper bound.
No optimum need be returned by the optimizer; one rational dual witness suffices. -/
theorem lp_certifies_log_upper {Ω I J : Type*} [Fintype Ω] [Fintype I] [Fintype J]
    (law reference base continuation : Ω → ℚ) (exposure : Ω → J → ℚ)
    (order : Ω → ℕ) (A : I → J → ℚ) (b dual : I → ℚ)
    (hlaw : ∀ w, 0 ≤ law w) (href : ∀ w, 0 < reference w)
    (hdual : DualFeasible A (fun j => -logTangentCoefficients law reference exposure j) dual)
    (quantity : J → ℚ) (hquantity : PrimalFeasible A b quantity)
    (hwealth : ∀ w, 0 < affineWealth base exposure quantity w) :
    jointLogUtility law (affineWealth base exposure quantity) continuation ≤
      ((jointLogTangentUpper law reference base continuation order - dot dual b : ℚ) : ℝ) := by
  have ht := jointLog_tangent_upper law reference (affineWealth base exposure quantity)
    continuation order hlaw href hwealth
  rw [jointLogTangent_affine_identity] at ht
  have hd := weak_duality A b dual
    (fun j => -logTangentCoefficients law reference exposure j) quantity hquantity hdual
  have hneg : dot (fun j => -logTangentCoefficients law reference exposure j) quantity =
      -dot (logTangentCoefficients law reference exposure) quantity := by
    simp [dot, Finset.sum_neg_distrib]
  rw [hneg] at hd
  have hbound : jointLogTangentUpper law reference base continuation order +
      dot (logTangentCoefficients law reference exposure) quantity ≤
      jointLogTangentUpper law reference base continuation order - dot dual b := by linarith
  exact le_trans ht (by exact_mod_cast hbound)

def mixtureLaw {Ω Θ : Type*} [Fintype Θ]
    (laws : Θ → Ω → ℚ) (mix : Θ → ℚ) : Ω → ℚ :=
  fun w => ∑ θ, mix θ * laws θ w

theorem mixtureLaw_nonneg {Ω Θ : Type*} [Fintype Θ]
    (laws : Θ → Ω → ℚ) (mix : Θ → ℚ)
    (hm : ∀ θ, 0 ≤ mix θ) (hlaw : ∀ θ w, 0 ≤ laws θ w) :
    ∀ w, 0 ≤ mixtureLaw laws mix w := by
  intro w
  exact Finset.sum_nonneg fun θ _ => mul_nonneg (hm θ) (hlaw θ w)

theorem mixtureLaw_normalized {Ω Θ : Type*} [Fintype Ω] [Fintype Θ]
    (laws : Θ → Ω → ℚ) (mix : Θ → ℚ)
    (hm : ∑ θ, mix θ = 1) (hlaw : ∀ θ, ∑ w, laws θ w = 1) :
    ∑ w, mixtureLaw laws mix w = 1 := by
  unfold mixtureLaw
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hlaw, mul_one]
  exact hm

theorem jointLog_mixture {Ω Θ : Type*} [Fintype Ω] [Fintype Θ]
    (laws : Θ → Ω → ℚ) (mix : Θ → ℚ) (wealth continuation : Ω → ℚ) :
    jointLogUtility (mixtureLaw laws mix) wealth continuation =
      ∑ θ, (mix θ : ℝ) * jointLogUtility (laws θ) wealth continuation := by
  unfold jointLogUtility mixtureLaw
  push_cast
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

/-- Any mixture of complete model laws bounds the robust minimum from above. -/
theorem robust_le_mixture {Ω Θ : Type*} [Fintype Ω] [Fintype Θ] [Nonempty Θ]
    (laws : Θ → Ω → ℚ) (mix : Θ → ℚ) (wealth continuation : Ω → ℚ)
    (hm : ∀ θ, 0 ≤ mix θ) (hms : ∑ θ, mix θ = 1) :
    robustJointLog laws wealth continuation ≤
      jointLogUtility (mixtureLaw laws mix) wealth continuation := by
  rw [jointLog_mixture]
  have hle : ∀ θ, robustJointLog laws wealth continuation ≤
      jointLogUtility (laws θ) wealth continuation :=
    fun θ => Finset.inf'_le _ (Finset.mem_univ θ)
  have h := Finset.sum_le_sum (fun θ (_ : θ ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hle θ) (show (0 : ℝ) ≤ (mix θ : ℝ) by exact_mod_cast hm θ))
  rw [← Finset.sum_mul] at h
  have hsumR : ∑ θ, (mix θ : ℝ) = 1 := by exact_mod_cast hms
  simpa [hsumR] using h

/-- Complete rational upper certificate for joint robust log-growth over an LP feasible set. -/
theorem robust_lp_log_upper
    {Ω Θ I J : Type*} [Fintype Ω] [Fintype Θ] [Nonempty Θ] [Fintype I] [Fintype J]
    (laws : Θ → Ω → ℚ) (mix : Θ → ℚ) (reference base continuation : Ω → ℚ)
    (exposure : Ω → J → ℚ) (order : Ω → ℕ) (A : I → J → ℚ) (b dual : I → ℚ)
    (hm : ∀ θ, 0 ≤ mix θ) (hms : ∑ θ, mix θ = 1)
    (hlaw : ∀ θ w, 0 ≤ laws θ w) (href : ∀ w, 0 < reference w)
    (hdual : DualFeasible A
      (fun j => -logTangentCoefficients (mixtureLaw laws mix) reference exposure j) dual)
    (quantity : J → ℚ) (hquantity : PrimalFeasible A b quantity)
    (hwealth : ∀ w, 0 < affineWealth base exposure quantity w) :
    robustJointLog laws (affineWealth base exposure quantity) continuation ≤
      ((jointLogTangentUpper (mixtureLaw laws mix) reference base continuation order - dot dual b : ℚ) : ℝ) :=
  le_trans (robust_le_mixture laws mix _ continuation hm hms)
    (lp_certifies_log_upper (mixtureLaw laws mix) reference base continuation exposure order
      A b dual (mixtureLaw_nonneg laws mix hm hlaw) href hdual quantity hquantity hwealth)

/-- The same portfolio upper certificate with normalized canonical laws in its type. The minimum
is over this declared finite family; no finite subset is silently identified with all of `K`. -/
theorem discrete_robust_lp_log_upper
    {n : ℕ} {Θ I J : Type*} [Fintype Θ] [Nonempty Θ] [Fintype I] [Fintype J]
    (laws : Θ → DiscreteLaw n) (mix : Θ → ℚ) (reference base continuation : Fin n → ℚ)
    (exposure : Fin n → J → ℚ) (order : Fin n → ℕ) (A : I → J → ℚ) (b dual : I → ℚ)
    (hm : ∀ θ, 0 ≤ mix θ) (hms : ∑ θ, mix θ = 1)
    (href : ∀ w, 0 < reference w)
    (hdual : DualFeasible A
      (fun j => -logTangentCoefficients (mixtureLaw (fun θ => (laws θ).prob) mix) reference exposure j) dual)
    (quantity : J → ℚ) (hquantity : PrimalFeasible A b quantity)
    (hwealth : ∀ w, 0 < affineWealth base exposure quantity w) :
    robustJointLog (fun θ => (laws θ).prob) (affineWealth base exposure quantity) continuation ≤
      ((jointLogTangentUpper (mixtureLaw (fun θ => (laws θ).prob) mix)
        reference base continuation order - dot dual b : ℚ) : ℝ) :=
  robust_lp_log_upper (fun θ => (laws θ).prob) mix reference base continuation exposure order
    A b dual hm hms (fun θ => (laws θ).nonneg) href hdual quantity hquantity hwealth

/-- A probability-domain LP dual certifies a growth lower bound over an arbitrary credal family,
including an infinite or nonconvex family. The domain must cover every member of that family.
This avoids treating a finite sample of models as a robust lower certificate. -/
theorem credal_lp_log_lower {n : ℕ} {I : Type*} [Fintype I]
    (K : Set (DiscreteLaw n)) (wealth continuation : Fin n → ℚ) (order : Fin n → ℕ)
    (A : I → Fin n → ℚ) (b dual : I → ℚ)
    (hcover : ∀ p ∈ K, PrimalFeasible A b p.prob)
    (hwealth : ∀ w, 0 < wealth w)
    (hdual : DualFeasible A (fun w => logLower (wealth w) (order w) + continuation w) dual) :
    ∀ p ∈ K, (dot dual b : ℝ) ≤ jointLogUtility p.prob wealth continuation := by
  intro p hp
  have hlp := weak_duality A b dual
    (fun w => logLower (wealth w) (order w) + continuation w) p.prob (hcover p hp) hdual
  have hid : dot (fun w => logLower (wealth w) (order w) + continuation w) p.prob =
      jointLogLower p.prob wealth continuation order := by
    unfold dot jointLogLower
    apply Finset.sum_congr rfl
    intro w _
    ring
  rw [hid] at hlp
  exact le_trans (by exact_mod_cast hlp)
    (jointLog_encloses p.prob wealth continuation order p.nonneg hwealth).1

/-- A guaranteed utility over `K` is also below every mixture of whole laws selected from `K`.
The mixture need not itself be a member of the nonconvex family. -/
theorem guaranteed_le_adverse_mixture {n : ℕ} {Θ : Type*} [Fintype Θ] [Nonempty Θ]
    (K : Set (DiscreteLaw n)) (laws : Θ → DiscreteLaw n) (mix : Θ → ℚ)
    (wealth continuation : Fin n → ℚ) (guarantee : ℝ)
    (hmember : ∀ θ, laws θ ∈ K) (hm : ∀ θ, 0 ≤ mix θ) (hms : ∑ θ, mix θ = 1)
    (hguarantee : ∀ p ∈ K, guarantee ≤ jointLogUtility p.prob wealth continuation) :
    guarantee ≤ jointLogUtility (mixtureLaw (fun θ => (laws θ).prob) mix) wealth continuation := by
  have hfinite : guarantee ≤ robustJointLog (fun θ => (laws θ).prob) wealth continuation := by
    apply Finset.le_inf'
    intro θ _
    exact hguarantee (laws θ) (hmember θ)
  exact le_trans hfinite (robust_le_mixture (fun θ => (laws θ).prob) mix wealth continuation hm hms)

/-- Exact end-to-end bracket for robust growth on an arbitrary credal family: one LP dual over
probabilities establishes the candidate's lower guarantee; one tangent/portfolio LP dual
excludes every competing feasible guarantee above `lower + epsilon`. Both LPs are checked in
rationals and the candidate's trading feasibility is included in the conclusion. -/
theorem credal_portfolio_epsilon_certificate
    {n : ℕ} {Θ I J H : Type*} [Fintype Θ] [Nonempty Θ] [Fintype I] [Fintype J] [Fintype H]
    (K : Set (DiscreteLaw n)) (laws : Θ → DiscreteLaw n) (mix : Θ → ℚ)
    (reference base continuation : Fin n → ℚ) (exposure : Fin n → J → ℚ)
    (order : Fin n → ℕ) (A : I → J → ℚ) (b portfolioDual : I → ℚ)
    (probA : H → Fin n → ℚ) (probB probabilityDual : H → ℚ)
    (candidate : J → ℚ) (epsilon : ℚ)
    (hcandidate : PrimalFeasible A b candidate)
    (hcandidateWealth : ∀ w, 0 < affineWealth base exposure candidate w)
    (hcover : ∀ p ∈ K, PrimalFeasible probA probB p.prob)
    (hprobDual : DualFeasible probA
      (fun w => logLower (affineWealth base exposure candidate w) (order w) + continuation w) probabilityDual)
    (hmember : ∀ θ, laws θ ∈ K) (hm : ∀ θ, 0 ≤ mix θ) (hms : ∑ θ, mix θ = 1)
    (href : ∀ w, 0 < reference w)
    (hportfolioDual : DualFeasible A
      (fun j => -logTangentCoefficients (mixtureLaw (fun θ => (laws θ).prob) mix) reference exposure j)
      portfolioDual)
    (hgap : jointLogTangentUpper (mixtureLaw (fun θ => (laws θ).prob) mix)
        reference base continuation order - dot portfolioDual b - dot probabilityDual probB ≤ epsilon) :
    PrimalFeasible A b candidate ∧
    (∀ p ∈ K, (dot probabilityDual probB : ℝ) ≤
      jointLogUtility p.prob (affineWealth base exposure candidate) continuation) ∧
    ∀ quantity : J → ℚ, PrimalFeasible A b quantity →
      (∀ w, 0 < affineWealth base exposure quantity w) →
      ∀ guarantee : ℝ,
        (∀ p ∈ K, guarantee ≤ jointLogUtility p.prob (affineWealth base exposure quantity) continuation) →
        guarantee ≤ (dot probabilityDual probB : ℝ) + (epsilon : ℝ) := by
  refine ⟨hcandidate, credal_lp_log_lower K _ continuation order probA probB probabilityDual
    hcover hcandidateWealth hprobDual, ?_⟩
  intro quantity hquantity hwealth guarantee hguarantee
  have hmix := guaranteed_le_adverse_mixture K laws mix _ continuation guarantee
    hmember hm hms hguarantee
  have hupper := lp_certifies_log_upper (mixtureLaw (fun θ => (laws θ).prob) mix)
    reference base continuation exposure order A b portfolioDual
    (mixtureLaw_nonneg _ mix hm (fun θ => (laws θ).nonneg)) href hportfolioDual
    quantity hquantity hwealth
  have hgapR : (jointLogTangentUpper (mixtureLaw (fun θ => (laws θ).prob) mix)
        reference base continuation order : ℝ) - (dot portfolioDual b : ℝ) -
      (dot probabilityDual probB : ℝ) ≤ (epsilon : ℝ) := by exact_mod_cast hgap
  push_cast at hupper
  linarith

end SemArb.World.PortfolioCertificates
