import SemArb.World.PortfolioCertificates

/-!
# Rational certificates for real joint probability laws

Certificate coefficients and trading quantities are rational; nature's probabilities need not
be. `real_weak_duality` lifts a rational LP dual to every real feasible point. A probability LP
cover then certifies a log-growth lower guarantee over any set of real joint laws, including an
infinite or nonconvex set. Finite outcome coordinates must preserve the quantities being valued.
The projected LP variant permits separate slack and transport coordinates: only the specified
linear projection is the probability vector. Combine its lower bound with
`real_guaranteed_le_adverse_mixture` and `lp_certifies_log_upper` for the same epsilon bracket.

The upper certificate uses finitely many rational adverse laws whose membership in the real
credal family is proved. Their mixture need not belong to a nonconvex family. This is a sound
certificate when those witnesses exist; it does not assert that every credal family contains a
rational law, or replace the family by the selected witnesses.
-/

set_option autoImplicit false

namespace SemArb.World.RealGrowthCertificates

open scoped BigOperators
open LinearCertificates PortfolioCertificates

/-- Row evaluation on real feasible points with rational problem coefficients. -/
def realRow {I J : Type*} [Fintype J] (A : I → J → ℚ) (x : J → ℝ) (i : I) : ℝ :=
  ∑ j, (A i j : ℝ) * x j

/-- The real feasible domain covered by a rational LP certificate. -/
def RealPrimalFeasible {I J : Type*} [Fintype J]
    (A : I → J → ℚ) (b : I → ℚ) (x : J → ℝ) : Prop :=
  (∀ j, 0 ≤ x j) ∧ ∀ i, realRow A x i = (b i : ℝ)

theorem real_transpose_identity {I J : Type*} [Fintype I] [Fintype J]
    (A : I → J → ℚ) (y : I → ℚ) (x : J → ℝ) :
    (∑ i, (y i : ℝ) * realRow A x i) =
      ∑ j, (columnValue A y j : ℝ) * x j := by
  unfold realRow columnValue
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Rational dual inequalities bound the objective at every real feasible point. -/
theorem real_weak_duality {I J : Type*} [Fintype I] [Fintype J]
    (A : I → J → ℚ) (b y : I → ℚ) (c : J → ℚ) (x : J → ℝ)
    (hx : RealPrimalFeasible A b x) (hy : DualFeasible A c y) :
    (dot y b : ℝ) ≤ ∑ j, x j * (c j : ℝ) := by
  have heq : (∑ i, (y i : ℝ) * realRow A x i) = (dot y b : ℝ) := by
    simp_rw [hx.2]
    unfold dot
    push_cast
    rfl
  rw [← heq, real_transpose_identity]
  apply Finset.sum_le_sum
  intro j _
  rw [mul_comm (x j)]
  apply mul_le_mul_of_nonneg_right
  · exact_mod_cast hy j
  · exact hx.1 j

/-- Normalization and positivity of a whole real-valued joint law. -/
def RealProbability {n : ℕ} (p : Fin n → ℝ) : Prop :=
  (∀ w, 0 ≤ p w) ∧ ∑ w, p w = 1

/-- Embedding a canonical rational law into the real probability simplex. -/
def realLaw {n : ℕ} (p : DiscreteLaw n) : Fin n → ℝ := fun w => (p.prob w : ℝ)

theorem realLaw_probability {n : ℕ} (p : DiscreteLaw n) : RealProbability (realLaw p) := by
  constructor
  · intro w
    change (0 : ℝ) ≤ (p.prob w : ℝ)
    exact_mod_cast p.nonneg w
  · change (∑ w, (p.prob w : ℝ)) = 1
    exact_mod_cast p.sum_one

/-- Expected log growth under a real joint law, after all cash charges and with log continuation. -/
noncomputable def jointLogReal {n : ℕ} (p : Fin n → ℝ)
    (wealth continuation : Fin n → ℚ) : ℝ :=
  ∑ w, p w * (Real.log (wealth w : ℝ) + (continuation w : ℝ))

@[simp] theorem jointLogReal_rational {n : ℕ} (p : DiscreteLaw n)
    (wealth continuation : Fin n → ℚ) :
    jointLogReal (realLaw p) wealth continuation = jointLogUtility p.prob wealth continuation := rfl

/-- The same rational log endpoints bound expectations under arbitrary nonnegative real weights. -/
theorem jointLogReal_bounds {n : ℕ} (p : Fin n → ℝ)
    (wealth continuation : Fin n → ℚ) (order : Fin n → ℕ)
    (hp : ∀ w, 0 ≤ p w) (hw : ∀ w, 0 < wealth w) :
    (∑ w, p w * ((logLower (wealth w) (order w) + continuation w : ℚ) : ℝ)) ≤
      jointLogReal p wealth continuation ∧
    jointLogReal p wealth continuation ≤
      ∑ w, p w * ((logUpper (wealth w) (order w) + continuation w : ℚ) : ℝ) := by
  unfold jointLogReal
  push_cast
  constructor
  · apply Finset.sum_le_sum
    intro w _
    apply mul_le_mul_of_nonneg_left _ (hp w)
    have h := (logSeries_encloses (wealth w) (hw w) (order w)).1
    change ((logSeriesCenter (wealth w) (order w) - logSeriesRadius (wealth w) (order w) : ℚ) : ℝ) + _ ≤ _
    linarith
  · apply Finset.sum_le_sum
    intro w _
    apply mul_le_mul_of_nonneg_left _ (hp w)
    have h := (logSeries_encloses (wealth w) (hw w) (order w)).2
    change _ ≤ ((logSeriesCenter (wealth w) (order w) + logSeriesRadius (wealth w) (order w) : ℚ) : ℝ) + _
    linarith

/-- A rational probability-domain dual certifies a lower guarantee for every real law in K. -/
theorem real_credal_lp_log_lower {n : ℕ} {I : Type*} [Fintype I]
    (K : Set (Fin n → ℝ)) (wealth continuation : Fin n → ℚ) (order : Fin n → ℕ)
    (A : I → Fin n → ℚ) (b dual : I → ℚ)
    (hprobability : ∀ p ∈ K, RealProbability p)
    (hcover : ∀ p ∈ K, RealPrimalFeasible A b p)
    (hwealth : ∀ w, 0 < wealth w)
    (hdual : DualFeasible A (fun w => logLower (wealth w) (order w) + continuation w) dual) :
    ∀ p ∈ K, (dot dual b : ℝ) ≤ jointLogReal p wealth continuation := by
  intro p hp
  exact le_trans
    (real_weak_duality A b dual (fun w => logLower (wealth w) (order w) + continuation w)
      p (hcover p hp) hdual)
    (jointLogReal_bounds p wealth continuation order (hprobability p hp).1 hwealth).1

/-- Probability constraints may use separate slack, transport, or other lifted LP coordinates.
Every law in K has a real feasible lift whose specified projection is that law. The objective
is pulled back through the projection; extra LP coordinates are never treated as outcomes. -/
theorem real_credal_projected_lp_log_lower
    {n : ℕ} {I V : Type*} [Fintype I] [Fintype V]
    (K : Set (Fin n → ℝ)) (wealth continuation : Fin n → ℚ) (order : Fin n → ℕ)
    (A : I → V → ℚ) (b dual : I → ℚ) (projection : Fin n → V → ℚ)
    (hprobability : ∀ p ∈ K, RealProbability p)
    (hlift : ∀ p ∈ K, ∃ x : V → ℝ,
      RealPrimalFeasible A b x ∧ ∀ w, realRow projection x w = p w)
    (hwealth : ∀ w, 0 < wealth w)
    (hdual : DualFeasible A
      (columnValue projection (fun w => logLower (wealth w) (order w) + continuation w)) dual) :
    ∀ p ∈ K, (dot dual b : ℝ) ≤ jointLogReal p wealth continuation := by
  intro p hp
  obtain ⟨x, hx, hprojection⟩ := hlift p hp
  let value : Fin n → ℚ := fun w => logLower (wealth w) (order w) + continuation w
  have hweak := real_weak_duality A b dual (columnValue projection value) x hx hdual
  have hobj : (∑ v, x v * (columnValue projection value v : ℝ)) =
      ∑ w, p w * (value w : ℝ) := by
    calc
      _ = ∑ v, (columnValue projection value v : ℝ) * x v := by
        apply Finset.sum_congr rfl
        intro v _
        ring
      _ = ∑ w, (value w : ℝ) * realRow projection x w :=
        (real_transpose_identity projection value x).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro w _
        rw [hprojection w]
        ring
  rw [hobj] at hweak
  exact le_trans hweak
    (jointLogReal_bounds p wealth continuation order (hprobability p hp).1 hwealth).1

/-- A finite mixture of witnessed members bounds every guarantee over the full real family. -/
theorem real_guaranteed_le_adverse_mixture {n : ℕ} {Θ : Type*} [Fintype Θ] [Nonempty Θ]
    (K : Set (Fin n → ℝ)) (laws : Θ → DiscreteLaw n) (mix : Θ → ℚ)
    (wealth continuation : Fin n → ℚ) (guarantee : ℝ)
    (hmember : ∀ θ, realLaw (laws θ) ∈ K) (hm : ∀ θ, 0 ≤ mix θ) (hms : ∑ θ, mix θ = 1)
    (hguarantee : ∀ p ∈ K, guarantee ≤ jointLogReal p wealth continuation) :
    guarantee ≤ jointLogUtility (mixtureLaw (fun θ => (laws θ).prob) mix) wealth continuation := by
  rw [jointLog_mixture]
  have hle : ∀ θ, guarantee ≤ jointLogUtility (laws θ).prob wealth continuation := by
    intro θ
    exact hguarantee (realLaw (laws θ)) (hmember θ)
  have h := Finset.sum_le_sum (fun θ (_ : θ ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hle θ) (show (0 : ℝ) ≤ (mix θ : ℝ) by exact_mod_cast hm θ))
  rw [← Finset.sum_mul] at h
  have hsumR : ∑ θ, (mix θ : ℝ) = 1 := by exact_mod_cast hms
  simpa [hsumR] using h

/-- Complete rational epsilon certificate over arbitrary real joint laws. Candidate quantities,
LP data, series endpoints and adverse witnesses are rational; K itself need not be finite,
convex, or restricted to rational probabilities. -/
theorem real_credal_portfolio_epsilon_certificate
    {n : ℕ} {Θ I J H : Type*} [Fintype Θ] [Nonempty Θ] [Fintype I] [Fintype J] [Fintype H]
    (K : Set (Fin n → ℝ)) (laws : Θ → DiscreteLaw n) (mix : Θ → ℚ)
    (reference base continuation : Fin n → ℚ) (exposure : Fin n → J → ℚ)
    (order : Fin n → ℕ) (A : I → J → ℚ) (b portfolioDual : I → ℚ)
    (probA : H → Fin n → ℚ) (probB probabilityDual : H → ℚ)
    (candidate : J → ℚ) (epsilon : ℚ)
    (hcandidate : PrimalFeasible A b candidate)
    (hcandidateWealth : ∀ w, 0 < affineWealth base exposure candidate w)
    (hprobability : ∀ p ∈ K, RealProbability p)
    (hcover : ∀ p ∈ K, RealPrimalFeasible probA probB p)
    (hprobDual : DualFeasible probA
      (fun w => logLower (affineWealth base exposure candidate w) (order w) + continuation w) probabilityDual)
    (hmember : ∀ θ, realLaw (laws θ) ∈ K) (hm : ∀ θ, 0 ≤ mix θ) (hms : ∑ θ, mix θ = 1)
    (href : ∀ w, 0 < reference w)
    (hportfolioDual : DualFeasible A
      (fun j => -logTangentCoefficients (mixtureLaw (fun θ => (laws θ).prob) mix) reference exposure j)
      portfolioDual)
    (hgap : jointLogTangentUpper (mixtureLaw (fun θ => (laws θ).prob) mix)
        reference base continuation order - dot portfolioDual b - dot probabilityDual probB ≤ epsilon) :
    PrimalFeasible A b candidate ∧
    (∀ p ∈ K, (dot probabilityDual probB : ℝ) ≤
      jointLogReal p (affineWealth base exposure candidate) continuation) ∧
    ∀ quantity : J → ℚ, PrimalFeasible A b quantity →
      (∀ w, 0 < affineWealth base exposure quantity w) →
      ∀ guarantee : ℝ,
        (∀ p ∈ K, guarantee ≤ jointLogReal p (affineWealth base exposure quantity) continuation) →
        guarantee ≤ (dot probabilityDual probB : ℝ) + (epsilon : ℝ) := by
  refine ⟨hcandidate, real_credal_lp_log_lower K _ continuation order probA probB probabilityDual
    hprobability hcover hcandidateWealth hprobDual, ?_⟩
  intro quantity hquantity hwealth guarantee hguarantee
  have hmix := real_guaranteed_le_adverse_mixture K laws mix _ continuation guarantee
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

end SemArb.World.RealGrowthCertificates
