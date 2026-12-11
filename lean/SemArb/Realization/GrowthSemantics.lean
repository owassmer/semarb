import SemArb.Realization.GrowthCertificateFacts
import SemArb.World.GrowthCertificate

/-! The accepted executable certificate bounds the actual after-cost joint log objective.

The probability lower certificate covers every real point of the declared projected LP.
The upper certificate uses whole witnessed laws from that same domain and every feasible
rational portfolio with positive wealth in every supplied outcome coordinate.
-/

set_option autoImplicit false

namespace SemArb.Realization.GrowthSemantics

open scoped BigOperators
open Aeneas Aeneas.Std exact
open SemArb.Realization.Numbers SemArb.Realization.LinearKernel
open SemArb.Realization.GrowthLinear SemArb.Realization.GrowthCash
open SemArb.Realization.GrowthAdverse SemArb.Realization.GrowthCertificate
open SemArb.World

abbrev portfolioMatrix (p : growth_certificate.GrowthProblem) (n : Nat) :=
  absMatrix (matrixSlice p.portfolio_a) p.portfolio_b.val.length n

abbrev portfolioRhs (p : growth_certificate.GrowthProblem) :=
  absVector (vecSlice p.portfolio_b) p.portfolio_b.val.length

abbrev probabilityMatrix (p : growth_certificate.GrowthProblem) (n : Nat) :=
  absMatrix (matrixSlice p.credal.a) p.credal.b.val.length n

abbrev probabilityRhs (p : growth_certificate.GrowthProblem) :=
  absVector (vecSlice p.credal.b) p.credal.b.val.length

abbrev probabilityProjection (p : growth_certificate.GrowthProblem) (n : Nat) :=
  absMatrix (matrixSlice p.credal.projection) p.base_cash.val.length n

def projectedDomain (p : growth_certificate.GrowthProblem) (n : Nat) :
    Set (Fin p.base_cash.val.length → ℝ) :=
  World.GrowthCertificate.projectedCredal (probabilityMatrix p n) (probabilityRhs p)
    (probabilityProjection p n)

def afterCostWealth (p : growth_certificate.GrowthProblem) {n : Nat}
    (quantity : Fin n → ℚ) : Fin p.base_cash.val.length → ℚ :=
  World.affineWealth (fun i => baseValue p i.val)
    (fun i j => exposureValue p i.val j.val) quantity

abbrev continuationValue (p : growth_certificate.GrowthProblem) :=
  absVector (vecSlice p.continuation) p.base_cash.val.length

theorem vector_result_fin (v : alloc.vec.Vec num.Q) (n B : Nat) (f : Nat → ℚ)
    (h : VectorResult v n f B) : absVector (vecSlice v) n = fun i => f i.val := by
  funext i
  simpa [absVector] using h.2.2 i.val i.isLt

theorem matrix_result_fin (v : alloc.vec.Vec (alloc.vec.Vec num.Q)) (m n B : Nat)
    (f : Nat → Nat → ℚ) (h : MatrixResult v m n f B) :
    absMatrix (matrixSlice v) m n = fun i j => f i.val j.val := by
  funext i j
  simpa [absMatrix, rowAt, matrixSlice, alloc.vec.Vec.deref] using
    (h.2 i.val i.isLt).2.2 j.val j.isLt

theorem row_length (a : Slice (alloc.vec.Vec num.Q)) (m n : Nat)
    (h : MatrixShape a m n) (i : Fin m) : (rowAt a i.val).val.length = n := by
  have hi : i.val < a.val.length := by rw [h.1]; exact i.isLt
  simpa [rowAt, alloc.vec.Vec.deref, hi] using h.2 _ (List.getElem_mem hi)

theorem primal_fin_dims (a : Slice (alloc.vec.Vec num.Q)) (b x : Slice num.Q) (m n : Nat)
    (ha : MatrixShape a m n) (hb : b.val.length = m) (hx : x.val.length = n)
    (h : Nonnegative x ∧ RowEquations a b x) :
    LinearCertificates.PrimalFeasible (absMatrix a m n) (absVector b m) (absVector x n) := by
  refine ⟨fun j => h.1 j.val (by rw [hx]; exact j.isLt), ?_⟩
  intro i
  have hi := h.2 i.val (by rw [hb]; exact i.isLt)
  rw [dot_fin (rowAt a i.val) x n (row_length a m n ha i)] at hi
  exact hi

theorem dual_fin_dims (a : Slice (alloc.vec.Vec num.Q)) (c y : Slice num.Q) (m n : Nat)
    (ha : MatrixShape a m n) (hc : c.val.length = n) (h : DualFeasible a c y) :
    LinearCertificates.DualFeasible (absMatrix a m n) (absVector c n) (absVector y m) := by
  intro j
  have hj := h j.val (by rw [hc]; exact j.isLt)
  rw [columnDot_fin a y m n j ha.1] at hj
  exact hj

theorem probability_fin (v : Slice num.Q) (n : Nat) (hlen : v.val.length = n)
    (h : Probability v) :
    (∀ i : Fin n, 0 ≤ absVector v n i) ∧ ∑ i : Fin n, absVector v n i = 1 := by
  refine ⟨fun i => h.1 i.val (by rw [hlen]; exact i.isLt), ?_⟩
  have hsum := h.2
  rw [sumPrefix, hlen] at hsum
  rw [show (∑ i : Fin n, absVector v n i) =
    ∑ i ∈ Finset.range n, absQ (v.val.getD i .Zero) by
      exact Fin.sum_univ_eq_sum_range (fun i => absQ (v.val.getD i .Zero)) n]
  exact hsum

theorem candidate_wealth_eq (p : growth_certificate.GrowthProblem)
    (w : growth_certificate.GrowthCertificate) (checked : growth_certificate.CheckedGrowth)
    (liftColumns B : Nat) (s : GrowthBudget)
    (e : GrowthEvidence p w checked liftColumns B s) (i : Fin p.base_cash.val.length) :
    candidateWealth (vecSlice e.base) (vecSlice e.contribution) i.val =
      afterCostWealth p (absVector (vecSlice w.candidate) w.candidate.val.length) i := by
  unfold candidateWealth
  simp only [vecSlice_val]
  rw [e.baseResult.2.2 i.val i.isLt, e.contributionResult.2.2 i.val i.isLt]
  dsimp only
  rw [dot_fin (rowAt (matrixSlice e.exposure) i.val) (vecSlice w.candidate)
    w.candidate.val.length (by
      simpa [rowAt, matrixSlice, alloc.vec.Vec.deref] using (e.exposureResult.2 i.val i.isLt).1)]
  unfold afterCostWealth World.affineWealth LinearCertificates.dot
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [show absVector (rowAt (matrixSlice e.exposure) i.val) w.candidate.val.length j =
      exposureValue p i.val j.val by
      simpa [absVector, rowAt, matrixSlice, alloc.vec.Vec.deref] using
        (e.exposureResult.2 i.val i.isLt).2.2 j.val j.isLt]

theorem candidate_primal (p : growth_certificate.GrowthProblem)
    (w : growth_certificate.GrowthCertificate) (checked : growth_certificate.CheckedGrowth)
    (liftColumns B : Nat) (s : GrowthBudget) (shape : GrowthShape p w liftColumns)
    (e : GrowthEvidence p w checked liftColumns B s) :
    LinearCertificates.PrimalFeasible (portfolioMatrix p w.candidate.val.length) (portfolioRhs p)
      (absVector (vecSlice w.candidate) w.candidate.val.length) :=
  primal_fin_dims _ _ _ _ _ shape.portfolio (by simp) (by simp) e.candidatePrimal

theorem candidate_solvent (p : growth_certificate.GrowthProblem)
    (w : growth_certificate.GrowthCertificate) (checked : growth_certificate.CheckedGrowth)
    (liftColumns B : Nat) (s : GrowthBudget) (e : GrowthEvidence p w checked liftColumns B s) :
    ∀ i, 0 < afterCostWealth p (absVector (vecSlice w.candidate) w.candidate.val.length) i := by
  intro i
  have hi := (e.candidates.1.2.2 i.val i.isLt).2
  rw [(e.candidates.1.2.2 i.val i.isLt).1] at hi
  rw [← candidate_wealth_eq p w checked liftColumns B s e i]
  exact hi

theorem probability_cost_fin (p : growth_certificate.GrowthProblem)
    (w : growth_certificate.GrowthCertificate) (checked : growth_certificate.CheckedGrowth)
    (liftColumns B : Nat) (s : GrowthBudget) (shape : GrowthShape p w liftColumns)
    (e : GrowthEvidence p w checked liftColumns B s) :
    absVector (vecSlice e.probabilityCost) liftColumns =
      LinearCertificates.columnValue (probabilityProjection p liftColumns)
        (absVector (vecSlice e.lowerValues) p.base_cash.val.length) := by
  funext j
  rw [vector_result_fin _ _ _ _ e.probabilityCostResult]
  exact columnDot_fin _ _ _ _ j shape.projection.1

theorem lower_value_fin (p : growth_certificate.GrowthProblem)
    (w : growth_certificate.GrowthCertificate) (checked : growth_certificate.CheckedGrowth)
    (liftColumns B : Nat) (s : GrowthBudget)
    (e : GrowthEvidence p w checked liftColumns B s) :
    absQ checked.lower = LinearCertificates.dot
      (absVector (vecSlice w.probability_dual) p.credal.b.val.length) (probabilityRhs p) := by
  rw [e.lowerValue, dot_fin (vecSlice p.credal.b) (vecSlice w.probability_dual)
    p.credal.b.val.length (by simp)]
  simp [LinearCertificates.dot, mul_comm]

theorem candidate_lower_bound (p : growth_certificate.GrowthProblem)
    (w : growth_certificate.GrowthCertificate) (checked : growth_certificate.CheckedGrowth)
    (liftColumns B : Nat) (s : GrowthBudget) (shape : GrowthShape p w liftColumns)
    (e : GrowthEvidence p w checked liftColumns B s) :
    ∀ law ∈ projectedDomain p liftColumns,
      (absQ checked.lower : ℝ) ≤ RealGrowthCertificates.jointLogReal law
        (afterCostWealth p (absVector (vecSlice w.candidate) w.candidate.val.length))
        (continuationValue p) := by
  let logLower : Fin p.base_cash.val.length → ℚ := fun i =>
    absVector (vecSlice e.lowerValues) p.base_cash.val.length i - continuationValue p i
  have hlog : ∀ i, (logLower i : ℝ) ≤ Real.log
      (afterCostWealth p (absVector (vecSlice w.candidate) w.candidate.val.length) i : ℝ) := by
    intro i
    have hi := e.candidates.2.1.2.2 i.val i.isLt
    dsimp only at hi
    rw [candidate_wealth_eq p w checked liftColumns B s e i] at hi
    dsimp [logLower, absVector, continuationValue]
    simp only [vecSlice_val] at hi ⊢
    push_cast
    linarith
  have hcost : (fun i => logLower i + continuationValue p i) =
      absVector (vecSlice e.lowerValues) p.base_cash.val.length := by
    funext i
    dsimp [logLower]
    ring
  have hdual := dual_fin_dims (matrixSlice p.credal.a) (vecSlice e.probabilityCost)
    (vecSlice w.probability_dual) p.credal.b.val.length liftColumns
    shape.credal (by simpa using e.probabilityCostResult.1) e.probabilityDual
  rw [probability_cost_fin p w checked liftColumns B s shape e] at hdual
  have hcert := World.GrowthCertificate.projected_lower_of_enclosures
    (probabilityMatrix p liftColumns) (probabilityRhs p)
    (absVector (vecSlice w.probability_dual) p.credal.b.val.length)
    (probabilityProjection p liftColumns)
    (afterCostWealth p (absVector (vecSlice w.candidate) w.candidate.val.length))
    (continuationValue p) logLower hlog (by simpa only [hcost] using hdual)
  intro law hlaw
  rw [lower_value_fin p w checked liftColumns B s e]
  exact hcert law hlaw

def adverseLaw (p : growth_certificate.GrowthProblem)
    (w : growth_certificate.GrowthCertificate) (checked : growth_certificate.CheckedGrowth)
    (liftColumns B : Nat) (s : GrowthBudget) (shape : GrowthShape p w liftColumns)
    (e : GrowthEvidence p w checked liftColumns B s)
    (k : Fin w.adverse_lifts.val.length) : DiscreteLaw p.base_cash.val.length where
  prob i := projectedValue p.credal (rowAt (matrixSlice w.adverse_lifts) k.val) i.val
  nonneg i := (e.adverseMembers k.val k.isLt).2.1 i.val (by
    have hn : p.credal.projection.val.length = p.base_cash.val.length := by simpa using shape.projection.1
    rw [hn]
    exact i.isLt)
  sum_one := by
    have hsum := (e.adverseMembers k.val k.isLt).2.2
    have hn : p.credal.projection.val.length = p.base_cash.val.length := by simpa using shape.projection.1
    rw [hn] at hsum
    rw [Fin.sum_univ_eq_sum_range]
    exact hsum

theorem adverse_law_member (p : growth_certificate.GrowthProblem)
    (w : growth_certificate.GrowthCertificate) (checked : growth_certificate.CheckedGrowth)
    (liftColumns B : Nat) (s : GrowthBudget) (shape : GrowthShape p w liftColumns)
    (e : GrowthEvidence p w checked liftColumns B s)
    (k : Fin w.adverse_lifts.val.length) :
    RealGrowthCertificates.realLaw (adverseLaw p w checked liftColumns B s shape e k) ∈
      projectedDomain p liftColumns := by
  let lift := rowAt (matrixSlice w.adverse_lifts) k.val
  have hlift : lift.val.length = liftColumns := row_length _ _ _ shape.lifts k
  have hprimal := primal_fin_dims (matrixSlice p.credal.a) (vecSlice p.credal.b) lift
    p.credal.b.val.length liftColumns shape.credal (by simp) hlift (e.adverseMembers k.val k.isLt).1
  refine ⟨RealGrowthCertificates.realLaw_probability _,
    (fun j => (absVector lift liftColumns j : ℝ)), ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro j
      change (0 : ℝ) ≤ (absVector lift liftColumns j : ℝ)
      exact_mod_cast hprimal.1 j
    · intro i
      have hi := hprimal.2 i
      unfold LinearCertificates.rowValue at hi
      change (∑ j : Fin liftColumns,
        (absMatrix (matrixSlice p.credal.a) p.credal.b.val.length liftColumns i j : ℝ) *
        (absVector lift liftColumns j : ℝ)) =
        (absVector (vecSlice p.credal.b) p.credal.b.val.length i : ℝ)
      exact_mod_cast hi
  · intro i
    have hrow := dot_fin (rowAt (matrixSlice p.credal.projection) i.val) lift liftColumns
      (row_length _ _ _ shape.projection i)
    unfold LinearCertificates.dot at hrow
    change (∑ j : Fin liftColumns, (probabilityProjection p liftColumns i j : ℝ) *
      (absVector lift liftColumns j : ℝ)) = (projectedValue p.credal lift i.val : ℝ)
    exact_mod_cast hrow.symm

theorem adverse_mixture_fin (p : growth_certificate.GrowthProblem)
    (w : growth_certificate.GrowthCertificate) (checked : growth_certificate.CheckedGrowth)
    (liftColumns B : Nat) (s : GrowthBudget) (shape : GrowthShape p w liftColumns)
    (e : GrowthEvidence p w checked liftColumns B s) :
    absVector (vecSlice checked.adverse_law) p.base_cash.val.length =
      PortfolioCertificates.mixtureLaw
        (fun k => (adverseLaw p w checked liftColumns B s shape e k).prob)
        (absVector (vecSlice w.mixture) w.adverse_lifts.val.length) := by
  funext i
  rw [vector_result_fin _ _ _ _ e.adverseMixtureResult]
  dsimp only
  rw [columnDot_fin (matrixSlice e.adverseLaws) (vecSlice w.mixture)
    w.adverse_lifts.val.length p.base_cash.val.length i (by simpa using e.adverseLawsResult.1)]
  unfold LinearCertificates.columnValue PortfolioCertificates.mixtureLaw
  apply Finset.sum_congr rfl
  intro k _
  have hki := (e.adverseLawsResult.2 k.val k.isLt).2.2 i.val i.isLt
  change absMatrix (matrixSlice e.adverseLaws) w.adverse_lifts.val.length
      p.base_cash.val.length k i * _ = _
  rw [show absMatrix (matrixSlice e.adverseLaws) w.adverse_lifts.val.length
      p.base_cash.val.length k i =
      (adverseLaw p w checked liftColumns B s shape e k).prob i by
      simpa [absMatrix, rowAt, matrixSlice, alloc.vec.Vec.deref, adverseLaw] using hki]
  ring

theorem portfolio_cost_fin (p : growth_certificate.GrowthProblem)
    (w : growth_certificate.GrowthCertificate) (checked : growth_certificate.CheckedGrowth)
    (liftColumns B : Nat) (s : GrowthBudget)
    (e : GrowthEvidence p w checked liftColumns B s) :
    absVector (vecSlice e.portfolioCost) w.candidate.val.length = fun j =>
      -World.logTangentCoefficients (absVector (vecSlice checked.adverse_law) p.base_cash.val.length)
        (absVector (vecSlice w.reference) p.base_cash.val.length)
        (fun i j => exposureValue p i.val j.val) j := by
  funext j
  simp only [absVector, vecSlice_val]
  rw [e.portfolioCostResult.2.2 j.val j.isLt]
  dsimp only
  rw [e.coefficientResult.2.2 j.val j.isLt]
  rw [columnDot_fin (matrixSlice e.exposure) (vecSlice e.scaledLaw)
    p.base_cash.val.length w.candidate.val.length j (by simpa using e.exposureResult.1)]
  congr 1
  unfold LinearCertificates.columnValue World.logTangentCoefficients
  apply Finset.sum_congr rfl
  intro i _
  have hexposure := (e.exposureResult.2 i.val i.isLt).2.2 j.val j.isLt
  have hscaled := e.scaledLawResult.2.2 i.val i.isLt
  change absMatrix (matrixSlice e.exposure) p.base_cash.val.length w.candidate.val.length i j *
    absVector (vecSlice e.scaledLaw) p.base_cash.val.length i = _
  rw [show absMatrix (matrixSlice e.exposure) p.base_cash.val.length
      w.candidate.val.length i j = exposureValue p i.val j.val by
      simpa [absMatrix, rowAt, matrixSlice, alloc.vec.Vec.deref] using hexposure]
  rw [show absVector (vecSlice e.scaledLaw) p.base_cash.val.length i =
      absVector (vecSlice checked.adverse_law) p.base_cash.val.length i /
      absVector (vecSlice w.reference) p.base_cash.val.length i by
      simpa [absVector] using hscaled]
  ring

theorem tangent_prefix_fin (base reference upper continuation law : Slice num.Q) (n : Nat) :
    tangentPrefix base reference upper continuation law n =
      World.GrowthCertificate.tangentEnvelope (absVector law n) (absVector reference n)
        (absVector base n) (absVector continuation n) (absVector upper n) := by
  unfold tangentPrefix tangentTerm World.GrowthCertificate.tangentEnvelope absVector
  exact (Fin.sum_univ_eq_sum_range _ n).symm

theorem upper_value_fin (p : growth_certificate.GrowthProblem)
    (w : growth_certificate.GrowthCertificate) (checked : growth_certificate.CheckedGrowth)
    (liftColumns B : Nat) (s : GrowthBudget)
    (e : GrowthEvidence p w checked liftColumns B s) :
    absQ checked.upper = World.GrowthCertificate.tangentEnvelope
      (absVector (vecSlice checked.adverse_law) p.base_cash.val.length)
      (absVector (vecSlice w.reference) p.base_cash.val.length)
      (fun i => baseValue p i.val) (continuationValue p)
      (absVector (vecSlice e.referenceUpper) p.base_cash.val.length) -
      LinearCertificates.dot (absVector (vecSlice w.portfolio_dual) p.portfolio_b.val.length)
        (portfolioRhs p) := by
  rw [e.upperValue, tangent_prefix_fin, vector_result_fin _ _ _ _ e.baseResult]
  rw [dot_fin (vecSlice p.portfolio_b) (vecSlice w.portfolio_dual) p.portfolio_b.val.length (by simp)]
  simp [LinearCertificates.dot, mul_comm]

theorem portfolio_upper_bound (p : growth_certificate.GrowthProblem)
    (w : growth_certificate.GrowthCertificate) (checked : growth_certificate.CheckedGrowth)
    (liftColumns B : Nat) (s : GrowthBudget) (shape : GrowthShape p w liftColumns)
    (e : GrowthEvidence p w checked liftColumns B s)
    (quantity : Fin w.candidate.val.length → ℚ)
    (hquantity : LinearCertificates.PrimalFeasible (portfolioMatrix p w.candidate.val.length)
      (portfolioRhs p) quantity)
    (hwealth : ∀ i, 0 < afterCostWealth p quantity i) (guarantee : ℝ)
    (hguarantee : ∀ law ∈ projectedDomain p liftColumns,
      guarantee ≤ RealGrowthCertificates.jointLogReal law (afterCostWealth p quantity)
        (continuationValue p)) : guarantee ≤ (absQ checked.upper : ℝ) := by
  let : Nonempty (Fin w.adverse_lifts.val.length) := ⟨⟨0, shape.liftsNonempty⟩⟩
  have hmix := probability_fin (vecSlice w.mixture) w.adverse_lifts.val.length
    (by simpa using shape.mixture) e.mixtureProbability
  have hmixture := adverse_mixture_fin p w checked liftColumns B s shape e
  have hbound := RealGrowthCertificates.real_guaranteed_le_adverse_mixture
    (projectedDomain p liftColumns) (adverseLaw p w checked liftColumns B s shape e)
    (absVector (vecSlice w.mixture) w.adverse_lifts.val.length)
    (afterCostWealth p quantity) (continuationValue p) guarantee
    (adverse_law_member p w checked liftColumns B s shape e) hmix.1 hmix.2 hguarantee
  rw [← hmixture] at hbound
  have hlaw : ∀ i, 0 ≤ absVector (vecSlice checked.adverse_law) p.base_cash.val.length i := by
    rw [hmixture]
    exact PortfolioCertificates.mixtureLaw_nonneg _ _ hmix.1
      (fun k => (adverseLaw p w checked liftColumns B s shape e k).nonneg)
  have href : ∀ i : Fin p.base_cash.val.length,
      0 < absVector (vecSlice w.reference) p.base_cash.val.length i :=
    fun i => e.candidates.2.2.2 i.val i.isLt
  have hupper : ∀ i : Fin p.base_cash.val.length,
      Real.log (absVector (vecSlice w.reference) p.base_cash.val.length i : ℝ) ≤
        (absVector (vecSlice e.referenceUpper) p.base_cash.val.length i : ℝ) :=
    fun i => by simpa [absVector] using e.candidates.2.2.1.2.2 i.val i.isLt
  have hdual := dual_fin_dims (matrixSlice p.portfolio_a) (vecSlice e.portfolioCost)
    (vecSlice w.portfolio_dual) p.portfolio_b.val.length w.candidate.val.length
    shape.portfolio (by simpa using e.portfolioCostResult.1) e.portfolioDual
  rw [portfolio_cost_fin p w checked liftColumns B s e] at hdual
  have hcert := World.GrowthCertificate.portfolio_upper_of_enclosures
    (absVector (vecSlice checked.adverse_law) p.base_cash.val.length)
    (absVector (vecSlice w.reference) p.base_cash.val.length)
    (fun i : Fin p.base_cash.val.length => baseValue p i.val)
    (continuationValue p) (absVector (vecSlice e.referenceUpper) p.base_cash.val.length)
    (fun (i : Fin p.base_cash.val.length) (j : Fin w.candidate.val.length) => exposureValue p i.val j.val)
    (portfolioMatrix p w.candidate.val.length) (portfolioRhs p)
    (absVector (vecSlice w.portfolio_dual) p.portfolio_b.val.length)
    hlaw href hupper hdual quantity hquantity hwealth
  rw [← upper_value_fin p w checked liftColumns B s e] at hcert
  exact le_trans hbound hcert

/-- The complete economic conclusion refers only to the supplied problem and returned bracket. -/
structure GrowthEconomics (p : growth_certificate.GrowthProblem)
    (w : growth_certificate.GrowthCertificate) (checked : growth_certificate.CheckedGrowth)
    (liftColumns : Nat) : Prop where
  domainNonempty : (projectedDomain p liftColumns).Nonempty
  candidateFeasible : LinearCertificates.PrimalFeasible (portfolioMatrix p w.candidate.val.length)
    (portfolioRhs p) (absVector (vecSlice w.candidate) w.candidate.val.length)
  candidateValues : ∀ i : Fin p.base_cash.val.length,
    absVector (vecSlice checked.candidate_wealth) p.base_cash.val.length i =
      afterCostWealth p (absVector (vecSlice w.candidate) w.candidate.val.length) i
  candidatePositive : ∀ i,
    0 < afterCostWealth p (absVector (vecSlice w.candidate) w.candidate.val.length) i
  lowerGuaranteed : ∀ law ∈ projectedDomain p liftColumns,
    (absQ checked.lower : ℝ) ≤ RealGrowthCertificates.jointLogReal law
      (afterCostWealth p (absVector (vecSlice w.candidate) w.candidate.val.length)) (continuationValue p)
  upperUniversal : ∀ quantity : Fin w.candidate.val.length → ℚ,
    LinearCertificates.PrimalFeasible (portfolioMatrix p w.candidate.val.length) (portfolioRhs p) quantity →
    (∀ i, 0 < afterCostWealth p quantity i) → ∀ guarantee : ℝ,
    (∀ law ∈ projectedDomain p liftColumns, guarantee ≤
      RealGrowthCertificates.jointLogReal law (afterCostWealth p quantity) (continuationValue p)) →
    guarantee ≤ (absQ checked.upper : ℝ)
  ordered : absQ checked.lower ≤ absQ checked.upper
  exactGap : absQ checked.gap = absQ checked.upper - absQ checked.lower
  requestedGap : absQ checked.gap ≤ absQ w.maximum_gap

theorem growth_evidence_sound (p : growth_certificate.GrowthProblem)
    (w : growth_certificate.GrowthCertificate) (checked : growth_certificate.CheckedGrowth)
    (liftColumns B : Nat) (s : GrowthBudget) (shape : GrowthShape p w liftColumns)
    (e : GrowthEvidence p w checked liftColumns B s) : GrowthEconomics p w checked liftColumns := by
  refine ⟨?_, candidate_primal p w checked liftColumns B s shape e, ?_,
    candidate_solvent p w checked liftColumns B s e,
    candidate_lower_bound p w checked liftColumns B s shape e,
    portfolio_upper_bound p w checked liftColumns B s shape e,
    e.weakDuality, e.gapValue, e.gapBound⟩
  · exact ⟨_, adverse_law_member p w checked liftColumns B s shape e ⟨0, shape.liftsNonempty⟩⟩
  · intro i
    rw [show absVector (vecSlice checked.candidate_wealth) p.base_cash.val.length i =
        candidateWealth (vecSlice e.base) (vecSlice e.contribution) i.val from
        by simpa [absVector] using (e.candidates.1.2.2 i.val i.isLt).1]
    exact candidate_wealth_eq p w checked liftColumns B s e i

end SemArb.Realization.GrowthSemantics
