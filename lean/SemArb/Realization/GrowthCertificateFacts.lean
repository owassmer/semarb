import SemArb.Realization.GrowthCertificate
import SemArb.Realization.GrowthAdverse

/-! Representation, storage and actual intermediate results of the growth verifier.

The shape and storage predicates describe supplied matrices and machine arithmetic. Economic
claims, feasible probability lifts, hard solvency and both dual inequalities are conclusions.
-/

set_option autoImplicit false

namespace SemArb.Realization.GrowthCertificate

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.LinearKernel
open SemArb.Realization.GrowthLinear SemArb.Realization.GrowthCash
open SemArb.Realization.GrowthAdverse
open SemArb.Realization.Logarithm

abbrev vecSlice (v : alloc.vec.Vec num.Q) : Slice num.Q := alloc.vec.Vec.deref v
abbrev matrixSlice (v : alloc.vec.Vec (alloc.vec.Vec num.Q)) : Slice (alloc.vec.Vec num.Q) :=
  alloc.vec.Vec.deref v

@[simp] theorem vecSlice_val (v : alloc.vec.Vec num.Q) : (vecSlice v).val = v.val := by
  simp [vecSlice, alloc.vec.Vec.deref]

@[simp] theorem matrixSlice_val (v : alloc.vec.Vec (alloc.vec.Vec num.Q)) :
    (matrixSlice v).val = v.val := by
  simp [matrixSlice, alloc.vec.Vec.deref]

structure GrowthShape (p : growth_certificate.GrowthProblem)
    (w : growth_certificate.GrowthCertificate) (liftColumns : Nat) : Prop where
  cash : CashShape p (alloc.vec.Vec.len w.candidate)
  candidateNonempty : 0 < w.candidate.val.length
  liftsNonempty : 0 < w.adverse_lifts.val.length
  columnsNonempty : 0 < liftColumns
  reference : w.reference.val.length = p.base_cash.val.length
  projection : MatrixShape (matrixSlice p.credal.projection) p.base_cash.val.length liftColumns
  credal : MatrixShape (matrixSlice p.credal.a) p.credal.b.val.length liftColumns
  portfolio : MatrixShape (matrixSlice p.portfolio_a) p.portfolio_b.val.length w.candidate.val.length
  lifts : MatrixShape (matrixSlice w.adverse_lifts) w.adverse_lifts.val.length liftColumns
  mixture : w.mixture.val.length = w.adverse_lifts.val.length
  probabilityDual : w.probability_dual.val.length = p.credal.b.val.length
  portfolioDual : w.portfolio_dual.val.length = p.portfolio_b.val.length

structure GrowthWF (p : growth_certificate.GrowthProblem)
    (w : growth_certificate.GrowthCertificate) (B : Nat) : Prop where
  cash : CashWF p B
  continuation : SliceWF (vecSlice p.continuation) B
  portfolioA : MatrixWF (matrixSlice p.portfolio_a) B
  portfolioB : SliceWF (vecSlice p.portfolio_b) B
  credalA : MatrixWF (matrixSlice p.credal.a) B
  credalB : SliceWF (vecSlice p.credal.b) B
  projection : MatrixWF (matrixSlice p.credal.projection) B
  candidate : SliceWF (vecSlice w.candidate) B
  reference : SliceWF (vecSlice w.reference) B
  probabilityDual : SliceWF (vecSlice w.probability_dual) B
  lifts : MatrixWF (matrixSlice w.adverse_lifts) B
  mixture : SliceWF (vecSlice w.mixture) B
  portfolioDual : SliceWF (vecSlice w.portfolio_dual) B
  maximumGap : QWF w.maximum_gap
  maximumGapSize : qLimbs w.maximum_gap ≤ B

/-- Limb budgets are arithmetic resources, independent of acceptance or economic claims. -/
structure GrowthBudget where
  candidateInput : Nat
  logarithm : Nat
  probabilityCost : Nat
  projectedLaw : Nat
  adverseMixture : Nat
  tangentInput : Nat
  portfolioCost : Nat

structure GrowthResources (p : growth_certificate.GrowthProblem)
    (w : growth_certificate.GrowthCertificate) (liftColumns B : Nat) (s : GrowthBudget) : Prop where
  outcomes : p.base_cash.val.length < Usize.max
  quantities : w.candidate.val.length < Usize.max
  credalRows : p.credal.b.val.length < Usize.max
  portfolioRows : p.portfolio_b.val.length < Usize.max
  liftDimension : liftColumns < Usize.max
  laws : w.adverse_lifts.val.length < Usize.max
  candidateInput : 3 * B + 1 ≤ s.candidateInput
  contribution : w.candidate.val.length * (2 * (3 * B + 1) + 1) ≤ s.candidateInput
  logOutput : LogLimbs (2 * s.candidateInput + 1) w.log_terms.val ≤ s.logarithm
  probabilityCostInput : B ≤ s.logarithm + s.candidateInput + 1
  probabilityCost : p.base_cash.val.length * (2 * (s.logarithm + s.candidateInput + 1) + 1) ≤ s.probabilityCost
  probabilityCostRaw : B ≤ s.probabilityCost
  projectedLaw : liftColumns * (2 * B + 1) ≤ s.projectedLaw
  adverseMixture : w.adverse_lifts.val.length * (2 * (s.projectedLaw + B) + 1) ≤ s.adverseMixture
  tangentLog : s.logarithm ≤ s.tangentInput
  tangentCash : 3 * B + 1 ≤ s.tangentInput
  tangentLaw : s.adverseMixture ≤ s.tangentInput
  portfolioCost : p.base_cash.val.length * (4 * s.tangentInput + 1) ≤ s.portfolioCost
  portfolioCostRaw : B ≤ s.portfolioCost
  cashCap : 8 * B + 16 < Usize.max
  primalCap : 2 * (w.candidate.val.length * (2 * B + 1) + 2 * B) + 4 < Usize.max
  contributionCap : 2 * (w.candidate.val.length * (2 * (3 * B + 1) + 1) + 2 * (3 * B + 1)) + 4 < Usize.max
  candidateCap : 16 * (s.logarithm + s.candidateInput + 1) + 16 < Usize.max
  logarithmCap : 1024 * logStorage (2 * s.candidateInput + 1) w.log_terms.val + 4096 < Usize.max
  probabilityCostCap : 2 * (p.base_cash.val.length * (2 * (s.logarithm + s.candidateInput + 1) + 1) +
    2 * (s.logarithm + s.candidateInput + 1)) + 4 < Usize.max
  probabilityDualCap : 2 * (p.credal.b.val.length * (2 * s.probabilityCost + 1) + 2 * s.probabilityCost) + 4 < Usize.max
  lowerDotCap : 2 * (p.credal.b.val.length * (2 * B + 1) + 2 * B) + 4 < Usize.max
  liftCap : 2 * (liftColumns * (2 * B + 1) + 2 * B) + 4 < Usize.max
  projectedProbabilityCap : 2 * (p.base_cash.val.length * (liftColumns * (2 * B + 1) + 1) +
    liftColumns * (2 * B + 1)) + 6 < Usize.max
  mixtureProbabilityCap : 2 * (w.adverse_lifts.val.length * (B + 1) + B) + 6 < Usize.max
  adverseMixtureCap : 2 * (w.adverse_lifts.val.length * (2 * (s.projectedLaw + B) + 1) +
    2 * (s.projectedLaw + B)) + 4 < Usize.max
  tangentCap : 2 * (p.base_cash.val.length * (6 * s.tangentInput + 4) + 6 * s.tangentInput + 3) + 6 < Usize.max
  portfolioCostCap : 2 * (p.base_cash.val.length * (4 * s.tangentInput + 1) + 4 * s.tangentInput) + 4 < Usize.max
  portfolioDualCap : 2 * (p.portfolio_b.val.length * (2 * s.portfolioCost + 1) + 2 * s.portfolioCost) + 4 < Usize.max
  upperDotCap : 2 * (p.portfolio_b.val.length * (2 * B + 1) + 2 * B) + 4 < Usize.max
  finalCap : 16 * (p.base_cash.val.length * (6 * s.tangentInput + 4) +
    p.portfolio_b.val.length * (2 * B + 1) + p.credal.b.val.length * (2 * B + 1) + B + 1) + 16 < Usize.max

theorem sliceWF_mono (x : Slice num.Q) {B C : Nat} (h : SliceWF x B) (hle : B ≤ C) :
    SliceWF x C := fun q hq => ⟨(h q hq).1, le_trans (h q hq).2 hle⟩

theorem matrixWF_mono (x : Slice (alloc.vec.Vec num.Q)) {B C : Nat}
    (h : MatrixWF x B) (hle : B ≤ C) : MatrixWF x C := by
  intro row hrow
  exact sliceWF_mono _ (h row hrow) hle

theorem vectorResult_mono (x : alloc.vec.Vec num.Q) (n : Nat) (f : Nat → ℚ)
    {B C : Nat} (h : VectorResult x n f B) (hle : B ≤ C) : VectorResult x n f C :=
  ⟨h.1, sliceWF_mono _ h.2.1 hle, h.2.2⟩

theorem matrixResult_shape (x : alloc.vec.Vec (alloc.vec.Vec num.Q)) (m n B : Nat)
    (f : Nat → Nat → ℚ) (h : MatrixResult x m n f B) :
    MatrixShape (matrixSlice x) m n := by
  refine ⟨by simpa [matrixSlice, alloc.vec.Vec.deref] using h.1, ?_⟩
  intro row hrow
  have hrow' : row ∈ x.val := by simpa [matrixSlice, alloc.vec.Vec.deref] using hrow
  obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hrow'
  have him : i < m := by simpa [h.1] using hi
  have hr := (h.2 i him).1
  rw [List.getD_eq_getElem _ _ hi, heq] at hr
  exact hr

theorem matrixResult_wf (x : alloc.vec.Vec (alloc.vec.Vec num.Q)) (m n B : Nat)
    (f : Nat → Nat → ℚ) (h : MatrixResult x m n f B) : MatrixWF (matrixSlice x) B := by
  intro row hrow
  have hrow' : row ∈ x.val := by simpa [matrixSlice, alloc.vec.Vec.deref] using hrow
  obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hrow'
  have him : i < m := by simpa [h.1] using hi
  have hr := (h.2 i him).2.1
  rw [List.getD_eq_getElem _ _ hi, heq] at hr
  exact hr

/-- All fields below are derived from the extracted checker's actual intermediates. -/
structure GrowthEvidence (p : growth_certificate.GrowthProblem)
    (w : growth_certificate.GrowthCertificate) (checked : growth_certificate.CheckedGrowth)
    (liftColumns B : Nat) (s : GrowthBudget) where
  base : alloc.vec.Vec num.Q
  exposure : alloc.vec.Vec (alloc.vec.Vec num.Q)
  contribution : alloc.vec.Vec num.Q
  lowerValues : alloc.vec.Vec num.Q
  referenceUpper : alloc.vec.Vec num.Q
  probabilityCost : alloc.vec.Vec num.Q
  adverseLaws : alloc.vec.Vec (alloc.vec.Vec num.Q)
  scaledLaw : alloc.vec.Vec num.Q
  coefficients : alloc.vec.Vec num.Q
  portfolioCost : alloc.vec.Vec num.Q
  baseResult : VectorResult base p.base_cash.val.length (baseValue p) (3 * B + 1)
  exposureResult : MatrixResult exposure p.base_cash.val.length w.candidate.val.length (exposureValue p) (3 * B + 1)
  contributionResult : VectorResult contribution p.base_cash.val.length
    (fun i => dot (rowAt (matrixSlice exposure) i) (vecSlice w.candidate))
    (w.candidate.val.length * (2 * (3 * B + 1) + 1))
  candidates : CandidateVectors (vecSlice base) (vecSlice contribution) (vecSlice w.reference)
    (vecSlice p.continuation) p.base_cash.val.length s.candidateInput s.logarithm
    (checked.candidate_wealth, lowerValues, referenceUpper)
  candidatePrimal : Nonnegative (vecSlice w.candidate) ∧
    RowEquations (matrixSlice p.portfolio_a) (vecSlice p.portfolio_b) (vecSlice w.candidate)
  probabilityCostResult : VectorResult probabilityCost liftColumns
    (columnDot (matrixSlice p.credal.projection) (vecSlice lowerValues)) s.probabilityCost
  probabilityDual : DualFeasible (matrixSlice p.credal.a) (vecSlice probabilityCost) (vecSlice w.probability_dual)
  lowerValue : absQ checked.lower = dot (vecSlice p.credal.b) (vecSlice w.probability_dual)
  adverseLawsResult : MatrixResult adverseLaws w.adverse_lifts.val.length p.base_cash.val.length
    (fun k => projectedValue p.credal (rowAt (matrixSlice w.adverse_lifts) k)) s.projectedLaw
  adverseMembers : ∀ k, k < w.adverse_lifts.val.length →
    FeasibleLift p.credal (rowAt (matrixSlice w.adverse_lifts) k)
  mixtureProbability : Probability (vecSlice w.mixture)
  adverseMixtureResult : VectorResult checked.adverse_law p.base_cash.val.length
    (columnDot (matrixSlice adverseLaws) (vecSlice w.mixture)) s.adverseMixture
  scaledLawResult : VectorResult scaledLaw p.base_cash.val.length
    (fun i => absQ (checked.adverse_law.val.getD i .Zero) / absQ (w.reference.val.getD i .Zero))
    (2 * s.tangentInput)
  coefficientResult : VectorResult coefficients w.candidate.val.length
    (columnDot (matrixSlice exposure) (vecSlice scaledLaw)) s.portfolioCost
  portfolioCostResult : VectorResult portfolioCost w.candidate.val.length
    (fun i => -absQ (coefficients.val.getD i .Zero)) s.portfolioCost
  portfolioDual : DualFeasible (matrixSlice p.portfolio_a) (vecSlice portfolioCost) (vecSlice w.portfolio_dual)
  upperValue : absQ checked.upper = tangentPrefix (vecSlice base) (vecSlice w.reference)
    (vecSlice referenceUpper) (vecSlice p.continuation) (vecSlice checked.adverse_law) p.base_cash.val.length -
    dot (vecSlice p.portfolio_b) (vecSlice w.portfolio_dual)
  lowerWF : QWF checked.lower
  upperWF : QWF checked.upper
  gapWF : QWF checked.gap
  gapValue : absQ checked.gap = absQ checked.upper - absQ checked.lower
  weakDuality : absQ checked.lower ≤ absQ checked.upper
  gapBound : absQ checked.gap ≤ absQ w.maximum_gap

end SemArb.Realization.GrowthCertificate
