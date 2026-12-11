import SemArb.Realization.PolicyLogRatio
import SemArb.Realization.PolicyLogReduction

/-! Representation budgets for normalized logarithm certificates follow original source
syntax and witness counts. A derived ratio never supplies its own domain or capacity. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace SemArb.Realization.PolicyLogRatio

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.LinearKernel
open SemArb.Realization.PolicyOperator SemArb.Realization.PolicyInvariant
open SemArb.Realization.PolicyState SemArb.Realization.PolicyStateCost
open SemArb.Realization.PolicyLogBound SemArb.Realization.PolicyLogComparison
open SemArb.Realization.PolicyResidual

structure RatioFollowupBudget (comparisons : Slice policy_log_bound.LogComparisonWitness)
    (logarithms : Slice policy_log_bound.LogBoundWitness) (terms : Std.U64)
    (S T M B C L K F R : Nat) : Prop where
  comparison_witnesses : ∀ witness ∈ comparisons.val, ComparisonRepresentation K witness ∧
    ImplicationProofResources B witness.floor_proof ∧ ImplicationProofResources B witness.comparison_proof
  logarithm_witnesses : ∀ witness ∈ logarithms.val,
    WitnessRepresentation L witness ∧ WitnessProofResources B witness
  total_length : M < Usize.max
  comparison_length : comparisons.val.length < Usize.max
  witness_length : logarithms.val.length < Usize.max
  reduced_coefficient_capacity : (M + comparisons.val.length) * (K + 1) ≤ L
  number_capacity : K ≤ L
  argument_remainder : 3 * (B + 1) * F ≤ R
  floor_form : F + 2 ≤ B
  floor_remainder : R + L + 5 ≤ C
  comparison_form : 2 * F + K + 2 ≤ B
  comparison_remainder : 2 * R + K + 6 ≤ C
  lower_form : S + comparisons.val.length + M * (M * (L + 1) + slopeStorage L terms + F + 4) ≤ B
  lower_remainder : T + comparisons.val.length * comparisonScalarStep K terms +
    M * (R + 2 * (M * (L + 1)) + endpointStorage L terms + 2 * slopeStorage L terms + 10) ≤ C
  reduction_arithmetic : 2 * (L + K + 1) + 4 < Usize.max
  ratio_logarithm : 1024 * Logarithm.logStorage K terms.val + 4096 < Usize.max
  ratio_contribution : 2 * (K + endpointStorage K terms) + 4 < Usize.max
  lower_coefficients : 2 * (M * (L + 1) + L + 1) + 4 < Usize.max
  lower_logarithm : 1024 * Logarithm.logStorage L terms.val + 4096 < Usize.max
  lower_contribution : 2 * (M * (L + 1) + slopeStorage L terms) + 4 < Usize.max

theorem normalized_comparison_resources (state : Slice Std.Usize)
    (target normalized : policy_residual.PolicyResidual)
    (premises : Slice policy_invariant.StateConstraint) (bounds : Slice Bound)
    (ratios : Slice policy_log_bound.LogRatioWitness)
    (comparisons : Slice policy_log_bound.LogComparisonWitness)
    (logarithms : Slice policy_log_bound.LogBoundWitness) (terms : Std.U64)
    (S T M B C L K N F R : Nat)
    (source : RatioSourceResources state target premises bounds ratios B C N F)
    (shape : NormalizedShape target ratios N F normalized)
    (hS : formLimbCap target.scalar ≤ S) (hT : remainderCost B target.scalar ≤ T)
    (hM : target.logarithms.val.length + ratios.val.length ≤ M)
    (hK : normalizedCoefficientCap target ratios N ≤ K)
    (budget : RatioFollowupBudget comparisons logarithms terms S T M B C L K F R) :
    ComparisonSourceResources state normalized premises bounds comparisons logarithms terms
      B C L K F R := by
  have hcount := le_trans shape.length hM
  have hcoeffCount := Nat.mul_le_mul_right (L + 1) hcount
  have hformStep : normalized.logarithms.val.length * (L + 1) + slopeStorage L terms + F + 4 ≤
      M * (L + 1) + slopeStorage L terms + F + 4 := by omega
  have hformTotal := Nat.mul_le_mul hcount hformStep
  have hremStep : R + 2 * (normalized.logarithms.val.length * (L + 1)) +
      endpointStorage L terms + 2 * slopeStorage L terms + 10 ≤
      R + 2 * (M * (L + 1)) + endpointStorage L terms + 2 * slopeStorage L terms + 10 := by omega
  have hremTotal := Nat.mul_le_mul hcount hremStep
  refine ⟨source.support, ?_, ?_, ?_, ?_, ?_, budget.comparison_witnesses,
    budget.logarithm_witnesses, lt_of_le_of_lt hcount budget.total_length,
    budget.comparison_length, budget.witness_length, ?_, budget.number_capacity,
    budget.floor_form, budget.floor_remainder, budget.comparison_form, budget.comparison_remainder,
    ?_, ?_, budget.reduction_arithmetic, budget.ratio_logarithm, budget.ratio_contribution,
    ?_, budget.lower_logarithm, ?_⟩
  · rw [shape.scalar]
    exact source.scalar_wf
  · intro term hterm
    exact (shape.logarithms term hterm).2.2.1
  · intro term hterm
    have h := shape.logarithms term hterm
    exact ⟨h.1, le_trans h.2.1 hK⟩
  · intro term hterm
    exact le_trans (syntax_form_cap term.argument) (shape.logarithms term hterm).2.2.2
  · intro term hterm
    exact le_trans (syntax_remainder_cost term.argument B)
      (le_trans (Nat.mul_le_mul_left (3 * (B + 1)) (shape.logarithms term hterm).2.2.2)
        budget.argument_remainder)
  · have hmono := Nat.mul_le_mul_right (K + 1) hcount
    have hbudget := budget.reduced_coefficient_capacity
    simp only [Nat.add_mul] at hbudget
    unfold comparisonCoefficientCap
    omega
  · rw [shape.scalar]
    have := budget.lower_form
    omega
  · rw [shape.scalar]
    have := budget.lower_remainder
    omega
  · have := budget.lower_coefficients
    omega
  · have := budget.lower_contribution
    omega

def RatioCertificateResources (state : Slice Std.Usize) (target : policy_residual.PolicyResidual)
    (premises : Slice policy_invariant.StateConstraint) (bounds : Slice Bound)
    (ratios : Slice policy_log_bound.LogRatioWitness)
    (comparisons : Slice policy_log_bound.LogComparisonWitness)
    (logarithms : Slice policy_log_bound.LogBoundWitness) (proof : policy_invariant.ImplicationProof)
    (terms : Std.U64) (B C L N F R : Nat) : Prop :=
  RatioSourceResources state target premises bounds ratios B C N F ∧
  ImplicationProofResources B proof ∧
  ∃ S T M K, formLimbCap target.scalar ≤ S ∧ remainderCost B target.scalar ≤ T ∧
    target.logarithms.val.length + ratios.val.length ≤ M ∧ normalizedCoefficientCap target ratios N ≤ K ∧
    RatioFollowupBudget comparisons logarithms terms S T M B C L K F R

end SemArb.Realization.PolicyLogRatio
