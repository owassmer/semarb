import SemArb.Realization.PolicyStateCost
import SemArb.Realization.PolicySourceBellman
import SemArb.Realization.PolicyInvariant

/-! A source-supported residual implication retains every original logarithm and every
valuation of the parent domain. Only consequences of original pointwise premises may be
subtracted; proof subdivisions do not change the source's joint law. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace SemArb.Realization.PolicyResidualImplication

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.LinearKernel
open SemArb.Realization.PolicyOperator SemArb.Realization.PolicyInvariant
open SemArb.Realization.PolicyState SemArb.Realization.PolicyStateCost
open SemArb.Realization.PolicyResidual SemArb.Realization.PolicySourceBellman
open scoped BigOperators

theorem log_term_clone_eq (term : policy_residual.LogTerm) :
    policy_residual.LogTerm.Insts.CoreCloneClone.clone term = ok term := by
  simp [policy_residual.LogTerm.Insts.CoreCloneClone.clone, q_clone_eq, expression_clone_eq]

def DualResult (state : Slice Std.Usize) (target : policy_residual.PolicyResidual)
    (premises : Slice policy_invariant.StateConstraint) (multipliers : Slice num.Q)
    (B C : Nat) : opt.Opt policy_residual.PolicyResidual → Prop
  | .None => True
  | .Some output =>
      output.logarithms.val = target.logarithms.val ∧
      multipliers.val.length = premises.val.length ∧
      DualPrefix state premises multipliers premises.val.length ∧
      Represents output.scalar (fun env => expressionValue target.scalar env -
        ∑ j ∈ Finset.range premises.val.length,
          weightAt multipliers j * constraintValue state.val (constraintAt premises j) env) ∧
      expressionCost B output.scalar ≤ residualCost state.val.length premises.val.length B C

theorem dual_value (state : Slice Std.Usize) (target output : policy_residual.PolicyResidual)
    (premises : Slice policy_invariant.StateConstraint) (multipliers : Slice num.Q)
    (B C : Nat) (h : DualResult state target premises multipliers B C (.Some output))
    (env : Std.Usize → ℚ) :
    value output env = value target env -
      ((∑ j ∈ Finset.range premises.val.length,
        weightAt multipliers j * constraintValue state.val (constraintAt premises j) env : ℚ) : ℝ) := by
  unfold value
  rw [represents_value output.scalar _ h.2.2.2.1 env, h.1, Rat.cast_sub]
  ring

structure ResidualResources (state : Slice Std.Usize) (target : policy_residual.PolicyResidual)
    (premises : Slice policy_invariant.StateConstraint) (logTerms : Std.U64)
    (B C L : Nat) : Prop where
  scalar_wf : ScalarExprWF target.scalar
  form_bound : formLimbCap target.scalar ≤ B
  remainder_cost : remainderCost B target.scalar ≤ C
  arguments_wf : LogArgumentsWF target.logarithms.val
  coefficients : ∀ term ∈ target.logarithms.val, QWF term.coefficient ∧ qLimbs term.coefficient ≤ L
  arguments : ∀ term ∈ target.logarithms.val,
    PolicyInterval.intervalLimbCap B term.argument < Usize.max ∧
    1024 * Logarithm.logStorage (PolicyInterval.intervalLimbCap B term.argument) logTerms.val + 4096 < Usize.max ∧
    logEndpointCap B term.argument logTerms ≤ L
  logarithm_length : target.logarithms.val.length < Usize.max
  scalar_interval_bound : PolicyNormalization.normalizationStorage
    (residualCost state.val.length premises.val.length B C) ≤ L
  storage : 2 * (residualCap target.logarithms.val.length L +
    weightedCap target.logarithms.val.length L + L + 1) + 4 < Usize.max

theorem normalization_storage_covers_interval (cost : Nat) :
    2 * cost + 10 ≤ PolicyNormalization.normalizationStorage cost := by
  simp only [PolicyNormalization.normalizationStorage, pow_two]
  nlinarith

/-- The representation needed by the actual interval evaluator is derived from the source
AST budget and the original logarithms; it is not an assumed property of an evaluated result. -/
theorem dual_representation (state : Slice Std.Usize) (target output : policy_residual.PolicyResidual)
    (premises : Slice policy_invariant.StateConstraint) (multipliers : Slice num.Q)
    (logTerms : Std.U64) (B C L : Nat)
    (resources : ResidualResources state target premises logTerms B C L)
    (h : DualResult state target premises multipliers B C (.Some output)) :
    ResidualRepresentation output logTerms B L := by
  refine ⟨h.2.2.2.1.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [h.1] using resources.arguments_wf
  · simpa only [h.1] using resources.coefficients
  · have hc := (expression_storage_bound B output.scalar).2
    have hs := h.2.2.2.2
    have hi := resources.scalar_interval_bound
    have hn := normalization_storage_covers_interval
      (residualCost state.val.length premises.val.length B C)
    omega
  · simpa only [h.1] using resources.arguments
  · simpa only [h.1] using resources.logarithm_length
  · simpa only [h.1] using resources.storage

def ResidualStatement (state : Slice Std.Usize) (target : policy_residual.PolicyResidual)
    (premises : Slice policy_invariant.StateConstraint) (bounds : Slice Bound) : Prop :=
  ∀ env, PolicyInterval.BoxContains bounds env →
    (∀ j, j < premises.val.length → 0 ≤ constraintValue state.val (constraintAt premises j) env) →
    0 ≤ value target env

def ResidualResult (state : Slice Std.Usize) (target : policy_residual.PolicyResidual)
    (premises : Slice policy_invariant.StateConstraint) (bounds : Slice Bound) :
    certificate.Verdict Unit → Prop
  | .Established _ => ResidualStatement state target premises bounds
  | .Refuted _ _ _ | .Rejected _ => True

theorem nonnegative_dual_target (state : Slice Std.Usize) (target output : policy_residual.PolicyResidual)
    (premises : Slice policy_invariant.StateConstraint) (multipliers : Slice num.Q)
    (B C : Nat) (h : DualResult state target premises multipliers B C (.Some output))
    (env : Std.Usize → ℚ)
    (hp : ∀ j, j < premises.val.length → 0 ≤ constraintValue state.val (constraintAt premises j) env)
    (hr : 0 ≤ value output env) : 0 ≤ value target env := by
  have hsum : 0 ≤ ∑ j ∈ Finset.range premises.val.length,
      weightAt multipliers j * constraintValue state.val (constraintAt premises j) env :=
    Finset.sum_nonneg fun j hj => mul_nonneg
      ((h.2.2.1 j (Finset.mem_range.mp hj)).2) (hp j (Finset.mem_range.mp hj))
  have hsumReal : (0 : ℝ) ≤ ((∑ j ∈ Finset.range premises.val.length,
      weightAt multipliers j * constraintValue state.val (constraintAt premises j) env : ℚ) : ℝ) := by
    exact_mod_cast hsum
  rw [dual_value state target output premises multipliers B C h env] at hr
  linarith

/-- The executable constructor derives its state-linear form from the original scalar and
copies the original weighted log vector exactly. Negative multipliers or malformed source
dimensions cannot yield a residual. -/
theorem residual_implication_spec (state : Slice Std.Usize) (target : policy_residual.PolicyResidual)
    (premises : Slice policy_invariant.StateConstraint) (multipliers : Slice num.Q)
    (B C : Nat) (ht : ScalarExprWF target.scalar) (hform : formLimbCap target.scalar ≤ B)
    (hcost : remainderCost B target.scalar ≤ C)
    (hp : ∀ premise ∈ premises.val, ConstraintResources premise B)
    (hpcost : ∀ premise ∈ premises.val, expressionCost B premise.remainder ≤ C)
    (hm : SliceWF multipliers B) (hlen : state.val.length < Usize.max)
    (hplen : premises.val.length < Usize.max) (hB : 1 ≤ B)
    (hcap : 2 * (B + premises.val.length * (2 * B + 1) + 2 * B) + 4 < Usize.max) :
    policy_residual_implication.residual_implication state target premises multipliers
      ⦃ result => DualResult state target premises multipliers B C result ⦄ := by
  unfold policy_residual_implication.residual_implication
  apply WP.spec_bind (state_form_storage_spec state target.scalar B ht hlen (by omega))
  rintro form ⟨hformValue, hformCost⟩
  have hf := formRep_mono state.val (expressionValue target.scalar)
    (formLimbCap target.scalar) B form hformValue hform
  apply WP.spec_bind (implication_residual_spec state form premises multipliers B C hf.2.1 hp
    (le_trans hformCost hcost) hpcost hm hlen hplen hcap)
  intro residual hresidual
  cases residual with
  | None => simp [DualResult]
  | Some scalar =>
    rw [vector_clone_eq policy_residual.LogTerm.Insts.CoreCloneClone target.logarithms
      (fun term _ => log_term_clone_eq term)]
    simp only [ok_bind, spec_ok, DualResult]
    refine ⟨trivial, hresidual.2.1, hresidual.2.2.1, ?_, hresidual.2.2.2.2⟩
    exact represents_congr _ _ _ hresidual.2.2.2.1
      (by intro env; rw [hf.2.2 env])

/-- The actual recursive checker proves the entire original residual at every source
valuation. A derived bound is established in the unchanged parent before intersection;
both children of a split retain the whole original parent domain between them. -/
theorem check_residual_implication_spec (state : Slice Std.Usize)
    (target : policy_residual.PolicyResidual) (premises : Slice policy_invariant.StateConstraint)
    (bounds : Slice Bound) (proof : policy_invariant.ImplicationProof) (logTerms : Std.U64)
    (B C L : Nat) (resources : ResidualResources state target premises logTerms B C L)
    (hp : ∀ premise ∈ premises.val, ConstraintResources premise B)
    (hpcost : ∀ premise ∈ premises.val, expressionCost B premise.remainder ≤ C)
    (hb : PolicyInterval.BoundsRepresentation bounds B)
    (hproof : ImplicationProofResources B proof)
    (hlen : state.val.length < Usize.max) (hplen : premises.val.length < Usize.max)
    (hblen : bounds.val.length < Usize.max) (hB : 1 ≤ B) (hC : 2 * B + 6 ≤ C)
    (capacity : ImplicationCapacity state.val.length premises.val.length B C proof) :
    policy_residual_implication.check_residual_implication state target premises bounds proof logTerms
      ⦃ result => ResidualResult state target premises bounds result ⦄ := by
  have hcap := (implication_capacity_base state.val.length premises.val.length B C proof capacity).1
  induction proof generalizing bounds with
  | Region multipliers =>
    rw [policy_residual_implication.check_residual_implication]
    apply WP.spec_bind (residual_implication_spec state target premises
      (alloc.vec.Vec.deref multipliers) B C resources.scalar_wf resources.form_bound
      resources.remainder_cost hp hpcost hproof hlen hplen hB hcap)
    intro residual hresidual
    cases residual with
    | None => simp [ResidualResult]
    | Some residual =>
      have representation := dual_representation state target residual premises
        (alloc.vec.Vec.deref multipliers) logTerms B C L resources hresidual
      apply WP.spec_bind (residual_interval_spec residual bounds logTerms B L representation hb)
      intro enclosure henclosure
      cases enclosure with
      | None => simp [ResidualResult]
      | Some interval =>
        apply WP.spec_bind (q_is_negative_spec interval.lower henclosure.1.lower_wf)
        intro negative hnegative
        cases negative with
        | true => simp [ResidualResult]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, spec_ok, ResidualResult]
          intro env henv hpremises
          have hnonnegative : 0 ≤ absQ interval.lower := by
            have : ¬absQ interval.lower < 0 := by simpa using hnegative.symm
            exact le_of_not_gt this
          have hreal : (0 : ℝ) ≤ (absQ interval.lower : ℝ) := by exact_mod_cast hnonnegative
          have hvalue := (henclosure.2 env henv).1
          rw [residualValue_eq_value residual representation.scalar_wf representation.arguments_wf env] at hvalue
          exact nonnegative_dual_target state target residual premises (alloc.vec.Vec.deref multipliers)
            B C hresidual env hpremises (le_trans hreal hvalue)
  | Split coordinate point lower upper ihlower ihupper =>
    obtain ⟨hpwf, hps, hlproof, huproof⟩ := hproof
    have lowerCapacity : ImplicationCapacity state.val.length premises.val.length B C lower :=
      implication_capacity_mono state.val.length premises.val.length state.val.length premises.val.length
        B C C (.Split coordinate point lower upper) lower capacity (Nat.le_refl _)
        (by simp only [conditionDepth]; omega) (by simp only [proofGuardCost]; omega)
    have upperCapacity : ImplicationCapacity state.val.length premises.val.length B C upper :=
      implication_capacity_mono state.val.length premises.val.length state.val.length premises.val.length
        B C C (.Split coordinate point lower upper) upper capacity (Nat.le_refl _)
        (by simp only [conditionDepth]; omega) (by simp only [proofGuardCost]; omega)
    rw [policy_residual_implication.check_residual_implication]
    apply WP.spec_bind (split_bounds_spec bounds coordinate point true B hblen hb hpwf hps (by omega))
    intro left hleft
    cases left with
    | None => simp [ResidualResult]
    | Some left =>
      apply WP.spec_bind (split_bounds_spec bounds coordinate point false B hblen hb hpwf hps (by omega))
      intro right hright
      cases right with
      | None => simp [ResidualResult]
      | Some right =>
        have hlres := split_result_resources bounds coordinate point true left B hleft hb hpwf hps
        have hrres := split_result_resources bounds coordinate point false right B hright hb hpwf hps
        apply WP.spec_bind (ihlower (alloc.vec.Vec.deref left) hlres.2 hlproof
          (by simpa [alloc.vec.Vec.deref, hlres.1] using hblen) lowerCapacity)
        intro leftVerdict hleftVerdict
        cases leftVerdict with
        | Refuted kind witness violation => simp [ResidualResult]
        | Rejected reason => simp [ResidualResult]
        | Established checked =>
          refine spec_mono (ihupper (alloc.vec.Vec.deref right) hrres.2 huproof
            (by simpa [alloc.vec.Vec.deref, hrres.1] using hblen) upperCapacity) ?_
          intro rightVerdict hrightVerdict
          cases rightVerdict with
          | Refuted kind witness violation => trivial
          | Rejected reason => trivial
          | Established checked =>
            intro env henv hpremises
            rcases split_results_cover bounds coordinate point left right hleft hright env henv with hside | hside
            · exact hleftVerdict env hside hpremises
            · exact hrightVerdict env hside hpremises
  | Bounds coordinate interval lower upper child _ihlower _ihupper ihchild =>
    obtain ⟨hir, hlproof, huproof, hcproof⟩ := hproof
    have lowerCapacity : ImplicationCapacity state.val.length premises.val.length B C lower :=
      implication_capacity_mono state.val.length premises.val.length state.val.length premises.val.length
        B C C (.Bounds coordinate interval lower upper child) lower capacity (Nat.le_refl _)
        (by simp only [conditionDepth]; omega) (by simp only [proofGuardCost]; omega)
    have upperCapacity : ImplicationCapacity state.val.length premises.val.length B C upper :=
      implication_capacity_mono state.val.length premises.val.length state.val.length premises.val.length
        B C C (.Bounds coordinate interval lower upper child) upper capacity (Nat.le_refl _)
        (by simp only [conditionDepth]; omega) (by simp only [proofGuardCost]; omega)
    have childCapacity : ImplicationCapacity state.val.length premises.val.length B C child :=
      implication_capacity_mono state.val.length premises.val.length state.val.length premises.val.length
        B C C (.Bounds coordinate interval lower upper child) child capacity (Nat.le_refl _)
        (by simp only [conditionDepth]; omega) (by simp only [proofGuardCost]; omega)
    rw [policy_residual_implication.check_residual_implication]
    apply WP.spec_bind (coordinate_bound_spec (Slice.len bounds) state coordinate interval.lower true B
      hlen hir.lower_wf hir.lower_size)
    intro lowerTarget hlowerTarget
    cases lowerTarget with
    | None => simp [ResidualResult]
    | Some lowerTarget =>
      apply WP.spec_bind (coordinate_bound_spec (Slice.len bounds) state coordinate interval.upper false B
        hlen hir.upper_wf hir.upper_size)
      intro upperTarget hupperTarget
      cases upperTarget with
      | None => simp [ResidualResult]
      | Some upperTarget =>
        have hlr : ConstraintResources lowerTarget B := by
          simpa only [Nat.max_eq_left hB] using hlowerTarget.2.1
        have hur : ConstraintResources upperTarget B := by
          simpa only [Nat.max_eq_left hB] using hupperTarget.2.1
        apply WP.spec_bind (check_implication_spec state lowerTarget premises bounds lower B C hlr hp
          (le_trans hlowerTarget.2.2.1 hC) hpcost hb hlproof hlen hplen hblen hB hC lowerCapacity.1 lowerCapacity.2)
        intro lowerVerdict hlowerVerdict
        cases lowerVerdict with
        | Refuted kind witness violation => simp [ResidualResult]
        | Rejected reason => simp [ResidualResult]
        | Established checked =>
          apply WP.spec_bind (check_implication_spec state upperTarget premises bounds upper B C hur hp
            (le_trans hupperTarget.2.2.1 hC) hpcost hb huproof hlen hplen hblen hB hC upperCapacity.1 upperCapacity.2)
          intro upperVerdict hupperVerdict
          cases upperVerdict with
          | Refuted kind witness violation => simp [ResidualResult]
          | Rejected reason => simp [ResidualResult]
          | Established checked =>
            apply WP.spec_bind (intersect_bounds_spec bounds coordinate interval B hblen hb hir (by omega))
            intro intersection hintersection
            cases intersection with
            | None => simp [ResidualResult]
            | Some next =>
              refine spec_mono (ihchild (alloc.vec.Vec.deref next) hintersection.2.1 hcproof
                (by simpa [alloc.vec.Vec.deref, hintersection.1] using hblen) childCapacity) ?_
              intro childVerdict hchildVerdict
              cases childVerdict with
              | Refuted kind witness violation => trivial
              | Rejected reason => trivial
              | Established checked =>
                intro env henv hpremises
                have hlo := hlowerVerdict env henv hpremises
                have hhi := hupperVerdict env henv hpremises
                rw [hlowerTarget.2.2.2 env] at hlo
                rw [hupperTarget.2.2.2 env] at hhi
                simp only [↓reduceIte, Bool.false_eq_true] at hlo hhi
                exact hchildVerdict env (hintersection.2.2 env henv ⟨by linarith, by linarith⟩) hpremises
  | Condition left right whenLe otherwise _ihWhenLe _ihOtherwise =>
    simp [policy_residual_implication.check_residual_implication, ResidualResult]

end SemArb.Realization.PolicyResidualImplication
