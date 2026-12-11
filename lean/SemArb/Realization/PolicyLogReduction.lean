import SemArb.Realization.PolicyLogComparison

/-! Every executable comparison preserves a lower bound for the full original residual.
All remaining logarithms then receive the existing exact source-bound verification. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000

namespace SemArb.Realization.PolicyLogComparison

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.LinearKernel
open SemArb.Realization.PolicyOperator SemArb.Realization.PolicyInvariant
open SemArb.Realization.PolicyResidual SemArb.Realization.PolicySourceBellman
open SemArb.Realization.PolicyResidualImplication
open SemArb.Realization.PolicyState SemArb.Realization.PolicyStateCost
open SemArb.Realization.PolicyLogBound

structure ReductionInvariant (state : Slice Std.Usize) (target : policy_residual.PolicyResidual)
    (premises : Slice policy_invariant.StateConstraint) (bounds : Slice Bound)
    (terms : Std.U64) (B N count : Nat) (reduction : policy_log_bound.LogReduction) : Prop where
  length : reduction.coefficients.val.length = target.logarithms.val.length
  coefficients : CoefficientsWF reduction.coefficients.val (comparisonCoefficientCap target N count)
  scalar_wf : ScalarExprWF reduction.scalar
  scalar_form : formLimbCap reduction.scalar ≤ formLimbCap target.scalar + count
  scalar_remainder : remainderCost B reduction.scalar ≤ remainderCost B target.scalar +
    count * comparisonScalarStep N terms
  lower : ∀ env, SourceHolds state premises bounds env →
    (expressionValue reduction.scalar env : ℝ) + weightedCoefficients target.logarithms.val reduction.coefficients.val env ≤
      value target env

theorem remaining_resources (state : Slice Std.Usize) (target : policy_residual.PolicyResidual)
    (premises : Slice policy_invariant.StateConstraint) (bounds : Slice Bound)
    (comparisons : Slice policy_log_bound.LogComparisonWitness)
    (logarithms : Slice policy_log_bound.LogBoundWitness) (terms : Std.U64)
    (B C L N F R : Nat)
    (resources : ComparisonSourceResources state target premises bounds comparisons logarithms terms B C L N F R)
    (coefficients : Slice num.Q) (output : alloc.vec.Vec policy_residual.LogTerm)
    (remaining : RemainingPrefix target coefficients L target.logarithms.val.length output)
    (scalar : Expression) (hs : ScalarExprWF scalar)
    (hf : formLimbCap scalar ≤ formLimbCap target.scalar + comparisons.val.length)
    (hr : remainderCost B scalar ≤ remainderCost B target.scalar +
      comparisons.val.length * comparisonScalarStep N terms) :
    LogSourceResources state { scalar, logarithms := output } premises bounds logarithms
      terms B C L F R := by
  have hlen := remaining.length
  have hcoefficientCount : output.val.length * (L + 1) ≤ target.logarithms.val.length * (L + 1) :=
    Nat.mul_le_mul_right (L + 1) hlen
  have hformStep : output.val.length * (L + 1) + slopeStorage L terms + F + 4 ≤
      target.logarithms.val.length * (L + 1) + slopeStorage L terms + F + 4 := by omega
  have hformTotal := Nat.mul_le_mul hlen hformStep
  have hremainderStep : R + 2 * (output.val.length * (L + 1)) + endpointStorage L terms + 2 * slopeStorage L terms + 10 ≤
      R + 2 * (target.logarithms.val.length * (L + 1)) + endpointStorage L terms + 2 * slopeStorage L terms + 10 := by omega
  have hremainderTotal := Nat.mul_le_mul hlen hremainderStep
  refine ⟨resources.support, hs, ?_, remaining.coefficient_representation, ?_, ?_,
    resources.logarithm_witnesses, lt_of_le_of_lt hlen resources.logarithm_length,
    resources.witness_length, resources.floor_form, resources.floor_remainder, ?_, ?_, ?_,
    resources.lower_logarithm, ?_⟩
  · intro term hterm
    obtain ⟨original, hmember, heq⟩ := remaining.arguments term hterm
    simpa only [heq] using resources.arguments_wf original hmember
  · intro term hterm
    obtain ⟨original, hmember, heq⟩ := remaining.arguments term hterm
    simpa only [heq] using resources.argument_form original hmember
  · intro term hterm
    obtain ⟨original, hmember, heq⟩ := remaining.arguments term hterm
    simpa only [heq] using resources.argument_remainder original hmember
  · simp only [formStepStorage, coefficientStorage]
    have := resources.lower_form
    omega
  · simp only [remainderStepStorage, coefficientStorage]
    have := resources.lower_remainder
    omega
  · simp only [coefficientStorage]
    have := resources.lower_coefficients
    omega
  · simp only [coefficientStorage]
    have := resources.lower_contribution
    omega

def ComparisonResidualResult (state : Slice Std.Usize) (target : policy_residual.PolicyResidual)
    (premises : Slice policy_invariant.StateConstraint) (bounds : Slice Bound)
    (logarithms : Slice policy_log_bound.LogBoundWitness) (terms : Std.U64)
    (B C L F R : Nat) : certificate.Verdict policy_residual.PolicyResidual → Prop
  | .Established reduced => LogSourceResources state reduced premises bounds logarithms terms B C L F R ∧
      ∀ env, SourceHolds state premises bounds env → value reduced env ≤ value target env
  | .Rejected _ | .Refuted _ _ _ => True

/-- The real reduction loop first groups all original coefficients, checks each source
comparison and exact mass update, and retains every nonzero remainder. Its postcondition
provides the existing lower-bound checker with source-derived storage and semantic bounds. -/
theorem log_comparison_residual_spec (state : Slice Std.Usize) (target : policy_residual.PolicyResidual)
    (premises : Slice policy_invariant.StateConstraint) (bounds : Slice Bound)
    (comparisons : Slice policy_log_bound.LogComparisonWitness)
    (logarithms : Slice policy_log_bound.LogBoundWitness) (terms : Std.U64)
    (B C L N F R : Nat)
    (resources : ComparisonSourceResources state target premises bounds comparisons logarithms terms B C L N F R)
    (capacities : ∀ witness ∈ comparisons.val,
      ComparisonProofCapacity state.val.length premises.val.length B C witness) :
    policy_log_bound.log_comparison_residual state target premises bounds comparisons terms
      ⦃ result => ComparisonResidualResult state target premises bounds logarithms terms B C L F R result ⦄ := by
  have hbase : target.logarithms.val.length * (N + 1) ≤ L := by
    have := resources.reduced_coefficient_capacity
    unfold comparisonCoefficientCap at this
    omega
  unfold policy_log_bound.log_comparison_residual
  rw [expression_clone_eq, ok_bind]
  apply WP.spec_bind (grouped_coefficients_spec target N resources.coefficients resources.logarithm_length
    (by have := resources.reduction_arithmetic; omega))
  intro coefficients hcoefficients
  unfold policy_log_bound.log_comparison_residual_loop
  apply loop.spec_decr_nat
    (measure := fun s : policy_log_bound.LogReduction × Std.Usize => comparisons.val.length - s.2.val)
    (inv := fun s => s.2.val ≤ comparisons.val.length ∧
      ReductionInvariant state target premises bounds terms B N s.2.val s.1)
  · rintro ⟨reduction, index⟩ ⟨hile, hinvariant⟩
    dsimp only at *
    unfold policy_log_bound.log_comparison_residual_loop.body
    by_cases hlt : index < Slice.len comparisons
    · rw [ite_eq_left hlt]
      have hi : index.val < comparisons.val.length := by simpa [Slice.len] using hlt
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec comparisons index hi), ok_bind]
      have hcapacity : comparisonCoefficientCap target N index.val ≤ L := by
        have hmono := Nat.mul_le_mul_right (N + 1) hile
        have := resources.reduced_coefficient_capacity
        unfold comparisonCoefficientCap at *
        omega
      apply WP.spec_bind (apply_log_comparison_spec state target premises bounds comparisons logarithms terms
        (comparisons.val[index.val]'hi) B C L N F R (comparisonCoefficientCap target N index.val)
        resources (List.getElem_mem hi) reduction hinvariant.length hinvariant.coefficients hcapacity hinvariant.scalar_wf
        (capacities _ (List.getElem_mem hi)))
      intro result hresult
      cases result with
      | Rejected reason => simp [ComparisonResidualResult]
      | Refuted kind location violation => simp [ComparisonResidualResult]
      | Established next =>
        apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize)
          (by have := resources.comparison_length; simp; omega))
        intro index1 hindex1
        have hv : index1.val = index.val + 1 := by simpa using hindex1
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, hresult.length, ?_, hresult.scalar_wf, ?_, ?_, ?_⟩, by omega⟩
        · have hcap : comparisonCoefficientCap target N index1.val =
              comparisonCoefficientCap target N index.val + N + 1 := by
            simp [comparisonCoefficientCap, hv, Nat.add_mul]
            omega
          simpa only [hcap] using hresult.coefficients
        · have := hinvariant.scalar_form
          have := hresult.scalar_form
          omega
        · have := hinvariant.scalar_remainder
          have := hresult.scalar_remainder
          rw [hv, Nat.add_mul, Nat.one_mul]
          omega
        · intro env hsource
          exact le_trans (hresult.lower env hsource) (hinvariant.lower env hsource)
    · rw [ite_eq_right hlt]
      have hend : index.val = comparisons.val.length := by
        have : ¬index.val < comparisons.val.length := by simpa [Slice.len] using hlt
        omega
      have hcapacity : comparisonCoefficientCap target N index.val ≤ L := by
        simpa only [hend] using resources.reduced_coefficient_capacity
      apply WP.spec_bind (remaining_logarithms_spec target (alloc.vec.Vec.deref reduction.coefficients) L
        (by simpa [alloc.vec.Vec.deref] using hinvariant.length)
        (by simpa [alloc.vec.Vec.deref] using coefficients_mono _ _ L hinvariant.coefficients hcapacity)
        resources.logarithm_length)
      intro result hremaining
      cases result with
      | None => exact False.elim hremaining
      | Some output =>
        rw [spec_ok]
        dsimp only
        have hresources := remaining_resources state target premises bounds comparisons logarithms terms
          B C L N F R resources (alloc.vec.Vec.deref reduction.coefficients) output hremaining
          reduction.scalar hinvariant.scalar_wf
          (by simpa only [hend] using hinvariant.scalar_form)
          (by simpa only [hend] using hinvariant.scalar_remainder)
        refine ⟨hresources, ?_⟩
        intro env hsource
        rw [value_expanded _ hresources.scalar_wf hresources.arguments_wf env, hremaining.value env]
        simpa only [weightedPrefix, weightedCoefficients, alloc.vec.Vec.deref, Slice.from_val]
          using hinvariant.lower env hsource
  · refine ⟨by simp, hcoefficients.1, hcoefficients.2.1, resources.scalar_wf, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro env _
      exact le_of_eq (initial_coefficients_value target coefficients.val resources.scalar_wf
        resources.arguments_wf hcoefficients.2.2 env)

end SemArb.Realization.PolicyLogComparison
