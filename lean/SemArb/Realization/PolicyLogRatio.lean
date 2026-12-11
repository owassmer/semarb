import SemArb.Realization.PolicyLogComparison

/-! Source-supported logarithm identities retain the original unbounded financial state.
The ratio is a source expression, and its product relation is checked in both directions.
The executable scan consumes the same coefficient mass from the original two log groups. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000

namespace SemArb.Realization.PolicyLogRatio

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.LinearKernel
open SemArb.Realization.PolicyOperator SemArb.Realization.PolicyInvariant
open SemArb.Realization.PolicyResidual SemArb.Realization.PolicySourceBellman
open SemArb.Realization.PolicyResidualImplication
open SemArb.Realization.PolicyState SemArb.Realization.PolicyStateCost
open SemArb.Realization.PolicyLogBound SemArb.Realization.PolicyLogComparison

attribute [local instance] Classical.propDecidable

/-- The real identity used by normalization. Positivity is proved on source support,
not inferred from a witness's chosen expression. -/
theorem log_product_ratio (u v r : ℝ) (hv : 0 < v) (hr : 0 < r) (hu : u = v * r) :
    Real.log u - Real.log v = Real.log r := by
  rw [hu, Real.log_mul (ne_of_gt hv) (ne_of_gt hr)]
  ring

def RatioIndices (target : policy_residual.PolicyResidual)
    (witness : policy_log_bound.LogRatioWitness) : Prop :=
  witness.numerator.val < target.logarithms.val.length ∧
  witness.denominator.val < target.logarithms.val.length ∧
  witness.numerator ≠ witness.denominator ∧
  (¬∃ earlier, earlier < witness.numerator.val ∧
    argumentAt target.logarithms.val earlier = argumentAt target.logarithms.val witness.numerator.val) ∧
  (¬∃ earlier, earlier < witness.denominator.val ∧
    argumentAt target.logarithms.val earlier = argumentAt target.logarithms.val witness.denominator.val)

theorem ratio_indices_valid_spec (target : policy_residual.PolicyResidual)
    (witness : policy_log_bound.LogRatioWitness)
    (hlen : target.logarithms.val.length < Usize.max) :
    policy_log_bound.ratio_indices_valid target witness ⦃ valid =>
      valid = true ↔ RatioIndices target witness ⦄ := by
  unfold policy_log_bound.ratio_indices_valid
  by_cases hn : witness.numerator >= alloc.vec.Vec.len target.logarithms
  · rw [ite_eq_left hn, spec_ok]
    have hn' : target.logarithms.val.length ≤ witness.numerator.val := by
      simpa [alloc.vec.Vec.len] using hn
    simp [RatioIndices, not_lt.mpr hn']
  · rw [ite_eq_right hn]
    have hn' : witness.numerator.val < target.logarithms.val.length := by
      simpa [alloc.vec.Vec.len] using lt_of_not_ge hn
    by_cases hd : witness.denominator >= alloc.vec.Vec.len target.logarithms
    · rw [ite_eq_left hd, spec_ok]
      have hd' : target.logarithms.val.length ≤ witness.denominator.val := by
        simpa [alloc.vec.Vec.len] using hd
      simp [RatioIndices, not_lt.mpr hd']
    · rw [ite_eq_right hd]
      have hd' : witness.denominator.val < target.logarithms.val.length := by
        simpa [alloc.vec.Vec.len] using lt_of_not_ge hd
      by_cases heq : witness.numerator = witness.denominator
      · simp [heq, RatioIndices]
      · rw [ite_eq_right heq]
        apply WP.spec_bind (earlier_argument_spec (alloc.vec.Vec.deref target.logarithms)
          witness.numerator (by simpa [alloc.vec.Vec.deref] using hn')
          (by simpa [alloc.vec.Vec.deref] using hlen))
        intro earlier hearlier
        simp [alloc.vec.Vec.deref] at hearlier
        cases earlier with
        | true =>
          simp only [↓reduceIte, spec_ok]
          have hseen : ∃ i, i < witness.numerator.val ∧
              argumentAt target.logarithms.val i = argumentAt target.logarithms.val witness.numerator.val :=
            hearlier.mp rfl
          simp [RatioIndices, hseen]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hfirst : ¬∃ i, i < witness.numerator.val ∧
              argumentAt target.logarithms.val i = argumentAt target.logarithms.val witness.numerator.val := by
            intro h
            exact Bool.false_ne_true (hearlier.mpr h)
          apply WP.spec_bind (earlier_argument_spec (alloc.vec.Vec.deref target.logarithms)
            witness.denominator (by simpa [alloc.vec.Vec.deref] using hd')
            (by simpa [alloc.vec.Vec.deref] using hlen))
          intro earlier hearlier
          cases earlier <;> simp_all [RatioIndices, alloc.vec.Vec.deref]


theorem syntax_form_cap (expression : Expression) :
    formLimbCap expression ≤ expressionCost 0 expression := by
  induction expression with
  | Mul a b iha ihb =>
    cases a <;> cases b <;> simp only [formLimbCap, expressionCost] at * <;> omega
  | _ => simp only [formLimbCap, expressionCost] at *; omega

theorem syntax_remainder_cost (expression : Expression) (B : Nat) :
    remainderCost B expression ≤ 3 * (B + 1) * expressionCost 0 expression := by
  have hcost : ∀ expression : Expression,
      expressionCost B expression ≤ (B + 1) * expressionCost 0 expression := by
    intro expression
    induction expression <;> simp only [expressionCost] at * <;> nlinarith
  have hrem : ∀ expression : Expression,
      remainderCost B expression ≤ 3 * expressionCost B expression := by
    intro expression
    induction expression with
    | Mul a b iha ihb =>
      cases a <;> cases b <;> simp only [remainderCost, expressionCost] at * <;> omega
    | _ => simp only [remainderCost, expressionCost] at *; omega
  have := hcost expression
  have := hrem expression
  nlinarith

theorem log_ratio_relation_spec (numerator denominator ratio : Expression) (F : Nat)
    (hn : ScalarExprWF numerator) (hd : ScalarExprWF denominator) (hr : ScalarExprWF ratio)
    (hns : expressionCost 0 numerator ≤ F) (hds : expressionCost 0 denominator ≤ F)
    (hrs : expressionCost 0 ratio ≤ F) :
    policy_log_bound.log_ratio_relation numerator denominator ratio ⦃ expression =>
      Represents expression (fun env => expressionValue numerator env -
        expressionValue denominator env * expressionValue ratio env) ∧
      expressionCost 0 expression ≤ 3 * F + 3 ⦄ := by
  unfold policy_log_bound.log_ratio_relation
  simp only [FeeExpression.multiply_expression_eq, ok_bind]
  apply WP.spec_bind (StructuralEquality.scalar_expr_eq_spec numerator (.Mul denominator ratio))
  intro equal hequal
  have hproduct := FeeExpression.represents_multiply denominator ratio _ _
    (expression_represents denominator hd) (expression_represents ratio hr)
  cases equal with
  | true =>
    have hsame := hequal.mp rfl
    simp only [↓reduceIte, num.Q.zero, constant_expression_eq, ok_bind, spec_ok]
    refine ⟨represents_congr (.Const .Zero) _ _
      (FeeExpression.represents_constant .Zero (by trivial)) ?_, ?_⟩
    · intro env
      rw [hsame, represents_value _ _ hproduct env]
      simp [absQ]
    · simp [expressionCost, qLimbs]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, subtract_expression_eq, spec_ok]
    exact ⟨represents_subtract numerator (.Mul denominator ratio) _ _
      (expression_represents numerator hn) hproduct,
      by simp only [expressionCost]; omega⟩

structure RatioWitnessResources (witness : policy_log_bound.LogRatioWitness)
    (B N F : Nat) : Prop where
  coefficient : PosQWF witness.coefficient
  coefficient_size : posQLimbs witness.coefficient ≤ N
  denominator_floor : QWF witness.denominator_floor
  denominator_floor_size : qLimbs witness.denominator_floor ≤ N
  ratio_floor : QWF witness.ratio_floor
  ratio_floor_size : qLimbs witness.ratio_floor ≤ N
  ratio : ScalarExprWF witness.ratio
  ratio_syntax : expressionCost 0 witness.ratio ≤ F
  floor_proof : ImplicationProofResources B witness.floor_proof
  ratio_floor_proof : ImplicationProofResources B witness.ratio_floor_proof
  product_lower_proof : ImplicationProofResources B witness.product_lower_proof
  product_upper_proof : ImplicationProofResources B witness.product_upper_proof

/-- Every budget is computed from source/witness syntax and list lengths. Neither a
finite wealth bound nor a successful normalization result occurs among the hypotheses. -/
structure RatioSourceResources (state : Slice Std.Usize) (target : policy_residual.PolicyResidual)
    (premises : Slice policy_invariant.StateConstraint) (bounds : Slice Bound)
    (ratios : Slice policy_log_bound.LogRatioWitness) (B C N F : Nat) : Prop where
  support : SupportResources state premises bounds B C
  scalar_wf : ScalarExprWF target.scalar
  arguments_wf : LogArgumentsWF target.logarithms.val
  arguments_syntax : ∀ term ∈ target.logarithms.val, expressionCost 0 term.argument ≤ F
  coefficients : ∀ term ∈ target.logarithms.val, QWF term.coefficient ∧ qLimbs term.coefficient ≤ N
  witnesses : ∀ witness ∈ ratios.val, RatioWitnessResources witness B N F
  total_length : target.logarithms.val.length + ratios.val.length < Usize.max
  floor_form : F + 2 ≤ B
  floor_remainder : 3 * (B + 1) * F + N + 5 ≤ C
  product_form : 3 * F + 6 ≤ B
  product_remainder : 3 * (B + 1) * (3 * F + 6) ≤ C
  coefficient_arithmetic :
    2 * (comparisonCoefficientCap target N ratios.val.length + N + 1) + 4 < Usize.max

def RatioSupport (state : Slice Std.Usize) (target : policy_residual.PolicyResidual)
    (premises : Slice policy_invariant.StateConstraint) (bounds : Slice Bound)
    (witness : policy_log_bound.LogRatioWitness) : certificate.Verdict Unit → Prop
  | .Established _ => RatioIndices target witness ∧
      ∀ env, SourceHolds state premises bounds env →
        0 < expressionValue (originalArgument target witness.denominator) env ∧
        0 < expressionValue witness.ratio env ∧
        expressionValue (originalArgument target witness.numerator) env =
          expressionValue (originalArgument target witness.denominator) env * expressionValue witness.ratio env
  | .Rejected _ | .Refuted _ _ _ => True

theorem source_expression_form (state : Slice Std.Usize) (expression : Expression)
    (value : (Std.Usize → ℚ) → ℚ) (B D : Nat)
    (hrep : Represents expression value) (hsyntax : expressionCost 0 expression ≤ D)
    (hform : D ≤ B) (hlen : state.val.length < Usize.max)
    (hcap : 2 * (B + 1) + 4 < Usize.max) :
    policy_state.state_form state expression ⦃ claim =>
      ConstraintResources claim B ∧ expressionCost B claim.remainder ≤ 3 * (B + 1) * D ∧
      ∀ env, constraintValue state.val claim env = value env ⦄ := by
  have hbound := le_trans (syntax_form_cap expression) (le_trans hsyntax hform)
  refine spec_mono (state_form_storage_spec state expression B hrep.1 hlen (by omega)) ?_
  rintro claim ⟨hclaim, hcost⟩
  have h := formRep_mono state.val (expressionValue expression) (formLimbCap expression) B
    claim hclaim hbound
  refine ⟨h.2.1, le_trans hcost (le_trans (syntax_remainder_cost expression B)
    (Nat.mul_le_mul_left (3 * (B + 1)) hsyntax)), ?_⟩
  intro env
  rw [h.2.2 env]
  exact represents_value _ _ hrep env

theorem check_log_ratio_support_spec (state : Slice Std.Usize)
    (target : policy_residual.PolicyResidual) (premises : Slice policy_invariant.StateConstraint)
    (bounds : Slice Bound) (ratios : Slice policy_log_bound.LogRatioWitness)
    (witness : policy_log_bound.LogRatioWitness) (B C N F : Nat)
    (resources : RatioSourceResources state target premises bounds ratios B C N F)
    (hw : witness ∈ ratios.val)
    (hcapacity : RatioProofCapacity state.val.length premises.val.length B C witness) :
    policy_log_bound.check_log_ratio_support state target premises bounds witness ⦃ result =>
      RatioSupport state target premises bounds witness result ⦄ := by
  have w := resources.witnesses witness hw
  obtain ⟨floorCapacity, ratioCapacity, lowerCapacity, upperCapacity⟩ := hcapacity
  have hlen : target.logarithms.val.length < Usize.max := by have := resources.total_length; omega
  have hformcap : 2 * (B + 1) + 4 < Usize.max := by
    have := resources.support.arithmetic
    have := resources.floor_form
    omega
  unfold policy_log_bound.check_log_ratio_support
  apply WP.spec_bind (ratio_indices_valid_spec target witness hlen)
  intro valid hvalid
  cases valid with
  | false => simp [RatioSupport]
  | true =>
    simp only [↓reduceIte]
    have hi := hvalid.mp rfl
    have hn := hi.1
    have hd := hi.2.1
    have hnm := List.getElem_mem hn
    have hdm := List.getElem_mem hd
    rw [alloc.vec.Vec.index_slice_index,
      eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec target.logarithms witness.numerator hn)]
    simp only [ok_bind]
    rw [alloc.vec.Vec.index_slice_index,
      eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec target.logarithms witness.denominator hd)]
    simp only [ok_bind]
    let numerator := (target.logarithms.val[witness.numerator.val]'hn).argument
    let denominator := (target.logarithms.val[witness.denominator.val]'hd).argument
    have hnf : ScalarExprWF numerator := resources.arguments_wf _ hnm
    have hdf : ScalarExprWF denominator := resources.arguments_wf _ hdm
    have hns : expressionCost 0 numerator ≤ F := resources.arguments_syntax _ hnm
    have hds : expressionCost 0 denominator ≤ F := resources.arguments_syntax _ hdm
    apply WP.spec_bind (check_argument_floor_spec state denominator premises bounds
      witness.denominator_floor witness.floor_proof B C hdf w.denominator_floor
      (by have := syntax_form_cap denominator; have := resources.floor_form; omega)
      (by have := syntax_remainder_cost denominator B; have := resources.floor_remainder
          have := w.denominator_floor_size
          have := Nat.mul_le_mul_left (3 * (B + 1)) hds; omega)
      resources.support w.floor_proof floorCapacity)
    intro floor hfloor
    cases floor with
    | Rejected reason => simp [RatioSupport]
    | Refuted kind loc violation => simp [RatioSupport]
    | Established checked =>
      apply WP.spec_bind (check_argument_floor_spec state witness.ratio premises bounds
        witness.ratio_floor witness.ratio_floor_proof B C w.ratio w.ratio_floor
        (by have := syntax_form_cap witness.ratio; have := resources.floor_form
            have := w.ratio_syntax; omega)
        (by have := syntax_remainder_cost witness.ratio B; have := resources.floor_remainder
            have := w.ratio_floor_size
            have := Nat.mul_le_mul_left (3 * (B + 1)) w.ratio_syntax; omega)
        resources.support w.ratio_floor_proof ratioCapacity)
      intro ratioFloor hratioFloor
      cases ratioFloor with
      | Rejected reason => simp [RatioSupport]
      | Refuted kind loc violation => simp [RatioSupport]
      | Established checked =>
        apply WP.spec_bind (log_ratio_relation_spec numerator denominator witness.ratio F
          hnf hdf w.ratio hns hds w.ratio_syntax)
        rintro relation ⟨hrelation, hrelationSyntax⟩
        apply WP.spec_bind (source_expression_form state relation _ B (3 * F + 6)
          hrelation (by omega) resources.product_form resources.support.state_length hformcap)
        rintro lowerClaim ⟨hlc, hlcost, hlvalue⟩
        apply WP.spec_bind (check_implication_spec state lowerClaim premises bounds
          witness.product_lower_proof B C hlc resources.support.premises_wf
          (le_trans hlcost resources.product_remainder) resources.support.premises_cost
          resources.support.bounds_representation w.product_lower_proof resources.support.state_length
          resources.support.premise_length resources.support.bounds_length resources.support.coefficient_capacity
          resources.support.remainder_capacity lowerCapacity.1 lowerCapacity.2)
        intro lower hlower
        cases lower with
        | Rejected reason => simp [RatioSupport]
        | Refuted kind loc violation => simp [RatioSupport]
        | Established checked =>
          simp only [num.Q.zero, constant_expression_eq, subtract_expression_eq, ok_bind]
          have hreverse := represents_subtract (.Const .Zero) relation _ _
            (FeeExpression.represents_constant .Zero (by trivial)) hrelation
          apply WP.spec_bind (source_expression_form state (.Add (.Const .Zero) (.Neg relation)) _
            B (3 * F + 6) hreverse (by simp only [expressionCost, qLimbs]; omega)
            resources.product_form resources.support.state_length hformcap)
          rintro upperClaim ⟨huc, hucost, huvalue⟩
          refine spec_mono (check_implication_spec state upperClaim premises bounds
            witness.product_upper_proof B C huc resources.support.premises_wf
            (le_trans hucost resources.product_remainder) resources.support.premises_cost
            resources.support.bounds_representation w.product_upper_proof resources.support.state_length
            resources.support.premise_length resources.support.bounds_length resources.support.coefficient_capacity
            resources.support.remainder_capacity upperCapacity.1 upperCapacity.2) ?_
          intro final hfinal
          cases final with
          | Rejected reason => trivial
          | Refuted kind loc violation => trivial
          | Established checked =>
            refine ⟨hi, ?_⟩
            rintro env ⟨hbox, hpremises⟩
            have hv := lt_of_lt_of_le hfloor.1 (hfloor.2 env hbox hpremises)
            have hr := lt_of_lt_of_le hratioFloor.1 (hratioFloor.2 env hbox hpremises)
            have hl := hlower env hbox hpremises
            have hu := hfinal env hbox hpremises
            rw [hlvalue env] at hl
            rw [huvalue env] at hu
            simp only [absQ] at hu
            have heq : expressionValue numerator env =
                expressionValue denominator env * expressionValue witness.ratio env := by linarith
            simpa only [originalArgument, List.getElem?_eq_getElem hn, List.getElem?_eq_getElem hd,
              numerator, denominator] using And.intro hv (And.intro hr heq)

structure RatioPrefix (state : Slice Std.Usize) (target : policy_residual.PolicyResidual)
    (premises : Slice policy_invariant.StateConstraint) (bounds : Slice Bound)
    (N F count : Nat) (reduction : policy_log_bound.RatioReduction) : Prop where
  length : reduction.coefficients.val.length = target.logarithms.val.length
  coefficients : CoefficientsWF reduction.coefficients.val (comparisonCoefficientCap target N count)
  ratio_count : reduction.logarithms.val.length = count
  logarithms : ∀ term ∈ reduction.logarithms.val,
    QWF term.coefficient ∧ qLimbs term.coefficient ≤ N ∧
    ScalarExprWF term.argument ∧ expressionCost 0 term.argument ≤ F
  value : ∀ env, SourceHolds state premises bounds env →
    expanded reduction.logarithms.val env +
      weightedCoefficients target.logarithms.val reduction.coefficients.val env =
      expanded target.logarithms.val env

private theorem coefficient_index_mut_eq (values : alloc.vec.Vec num.Q) (index : Std.Usize)
    (hi : index.val < values.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice num.Q) values index =
      ok (values.val[index.val]'hi, values.set index) := by
  rw [alloc.vec.Vec.index_mut_slice_index]
  obtain ⟨⟨value, back⟩, hresult, hvalue, hback⟩ :=
    exists_ok_of_spec (alloc.vec.Vec.index_mut_usize_spec values index hi)
  rw [hresult, hvalue, hback]

def RatioStepResult (state : Slice Std.Usize) (target : policy_residual.PolicyResidual)
    (premises : Slice policy_invariant.StateConstraint) (bounds : Slice Bound)
    (N F count : Nat) : certificate.Verdict policy_log_bound.RatioReduction → Prop
  | .Established after => RatioPrefix state target premises bounds N F (count + 1) after
  | .Rejected _ | .Refuted _ _ _ => True

theorem apply_log_ratio_spec (state : Slice Std.Usize) (target : policy_residual.PolicyResidual)
    (premises : Slice policy_invariant.StateConstraint) (bounds : Slice Bound)
    (ratios : Slice policy_log_bound.LogRatioWitness) (witness : policy_log_bound.LogRatioWitness)
    (B C N F count : Nat) (resources : RatioSourceResources state target premises bounds ratios B C N F)
    (hw : witness ∈ ratios.val) (hcount : count < ratios.val.length)
    (before : policy_log_bound.RatioReduction)
    (prior : RatioPrefix state target premises bounds N F count before)
    (hcapacity : RatioProofCapacity state.val.length premises.val.length B C witness) :
    policy_log_bound.apply_log_ratio state target premises bounds witness before ⦃ result =>
      RatioStepResult state target premises bounds N F count result ⦄ := by
  have w := resources.witnesses witness hw
  have hlen : target.logarithms.val.length < Usize.max := by have := resources.total_length; omega
  have hK : comparisonCoefficientCap target N count ≤ comparisonCoefficientCap target N ratios.val.length := by
    have hmono := Nat.mul_le_mul_right (N + 1) (Nat.le_of_lt hcount)
    unfold comparisonCoefficientCap
    omega
  unfold policy_log_bound.apply_log_ratio
  have hlength : alloc.vec.Vec.len before.coefficients = alloc.vec.Vec.len target.logarithms :=
    UScalar.eq_of_val_eq (by simpa [alloc.vec.Vec.len] using prior.length)
  simp only [hlength, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  apply WP.spec_bind (ratio_indices_valid_spec target witness hlen)
  intro valid hvalid
  cases valid with
  | false => simp [RatioStepResult]
  | true =>
    simp only [↓reduceIte]
    have hi := hvalid.mp rfl
    have hn := hi.1
    have hd := hi.2.1
    have hne : witness.numerator.val ≠ witness.denominator.val := by
      intro h
      exact hi.2.2.1 (UScalar.eq_of_val_eq h)
    have hnc : witness.numerator.val < before.coefficients.val.length := by have := prior.length; omega
    have hdc : witness.denominator.val < before.coefficients.val.length := by have := prior.length; omega
    have hnv : coefficientAtIndex before.coefficients.val witness.numerator.val =
        absQ (before.coefficients.val[witness.numerator.val]'hnc) := by
      simp only [coefficientAtIndex, List.getD_eq_getElem _ _ hnc]
    have hdv : coefficientAtIndex before.coefficients.val witness.denominator.val =
        absQ (before.coefficients.val[witness.denominator.val]'hdc) := by
      simp only [coefficientAtIndex, List.getD_eq_getElem _ _ hdc]
    rw [alloc.vec.Vec.index_slice_index,
      eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec before.coefficients witness.numerator hnc)]
    simp only [ok_bind]
    rw [alloc.vec.Vec.index_slice_index,
      eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec before.coefficients witness.denominator hdc)]
    simp only [ok_bind]
    have hnwf := prior.coefficients _ (List.getElem_mem hnc)
    have hdwf := prior.coefficients _ (List.getElem_mem hdc)
    apply WP.spec_bind (comparison_remainders_spec _ _ witness.coefficient
      (comparisonCoefficientCap target N count) N hnwf.1 hdwf.1 w.coefficient hnwf.2 hdwf.2
      w.coefficient_size (by have := resources.coefficient_arithmetic; omega))
    intro remainders hremainders
    cases remainders with
    | None => simp [RatioStepResult]
    | Some pair =>
      obtain ⟨left, right⟩ := pair
      obtain ⟨hlw, hls, hrw, hrs, hlv, hrv, _, _, _, _⟩ := hremainders
      apply WP.spec_bind (check_log_ratio_support_spec state target premises bounds ratios witness
        B C N F resources hw hcapacity)
      intro support hsupport
      cases support with
      | Rejected reason => simp [RatioStepResult]
      | Refuted kind loc violation => simp [RatioStepResult]
      | Established checked =>
        apply WP.spec_bind (posQ_to_q_spec witness.coefficient w.coefficient)
        rintro coefficient ⟨hcv, hcw, hcs⟩
        simp only [expression_clone_eq, ok_bind]
        apply WP.spec_bind (alloc.vec.Vec.push_spec before.logarithms
          ({ coefficient, argument := witness.ratio } : policy_residual.LogTerm)
          (by have := prior.ratio_count; have := resources.total_length; omega))
        intro logarithms hpush
        rw [coefficient_index_mut_eq before.coefficients witness.numerator hnc]
        simp only [ok_bind]
        have hsecond : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice num.Q)
            (before.coefficients.set witness.numerator left) witness.denominator ⦃ pair =>
            pair.2 = (before.coefficients.set witness.numerator left).set witness.denominator ⦄ := by
          rw [coefficient_index_mut_eq (before.coefficients.set witness.numerator left) witness.denominator
            (by simpa using hdc), spec_ok]
        apply WP.spec_bind hsecond
        rintro ⟨previous, back⟩ hback
        dsimp only at hback ⊢
        change (ok (certificate.Verdict.Established
          ({ coefficients := back right, logarithms } : policy_log_bound.RatioReduction))) ⦃ result =>
            RatioStepResult state target premises bounds N F count result ⦄
        rw [spec_ok]
        change RatioPrefix state target premises bounds N F (count + 1)
          { coefficients := back right, logarithms }
        rw [hback]
        have hcapacity : comparisonCoefficientCap target N (count + 1) =
            comparisonCoefficientCap target N count + N + 1 := by
          simp [comparisonCoefficientCap, Nat.add_mul]
          omega
        have hleft : absQ left = coefficientAtIndex before.coefficients.val witness.numerator.val -
            absPosQ witness.coefficient := by simpa only [hnv] using hlv
        have hright : absQ right = coefficientAtIndex before.coefficients.val witness.denominator.val +
            absPosQ witness.coefficient := by simpa only [hdv] using hrv
        refine ⟨by simpa using prior.length, ?_, ?_, ?_, ?_⟩
        · simp only [alloc.vec.Vec.set_val_eq, hcapacity]
          exact coefficients_set _ _ _ _
            (coefficients_set _ _ _ _ (coefficients_mono _ _ _ prior.coefficients (by omega)) hlw hls) hrw hrs
        · rw [hpush, List.length_append, List.length_singleton, prior.ratio_count]
        · intro term hterm
          rw [hpush] at hterm
          rcases List.mem_append.mp hterm with hbefore | hlast
          · exact prior.logarithms term hbefore
          · simp only [List.mem_singleton] at hlast
            subst term
            exact ⟨hcw, le_trans (le_of_eq hcs) w.coefficient_size, w.ratio, w.ratio_syntax⟩
        · intro env hsource
          simp only [alloc.vec.Vec.set_val_eq]
          rw [hpush, expanded_append, double_set_accounting target.logarithms.val before.coefficients.val
            witness.numerator.val witness.denominator.val left right (absPosQ witness.coefficient) env
            prior.length hn hd hne hleft hright, hcv]
          obtain ⟨hv, hr, hu⟩ := hsupport.2 env hsource
          have hlog : originalLog target.logarithms.val env witness.numerator.val -
              originalLog target.logarithms.val env witness.denominator.val =
              Real.log (expressionValue witness.ratio env : ℝ) := by
            simp only [originalArgument, List.getElem?_eq_getElem hn, List.getElem?_eq_getElem hd] at hv hu
            simp only [originalLog, dite_eq_left hn, dite_eq_left hd]
            exact log_product_ratio _ _ _ (by exact_mod_cast hv) (by exact_mod_cast hr)
              (by exact_mod_cast hu)
          rw [hlog]
          linarith [prior.value env hsource]

theorem log_term_clone_eq (term : policy_residual.LogTerm) :
    policy_residual.LogTerm.Insts.CoreCloneClone.clone term = ok term := by
  simp [policy_residual.LogTerm.Insts.CoreCloneClone.clone, q_clone_eq, expression_clone_eq]

theorem ratio_remainder_loop_spec (remaining prior : alloc.vec.Vec policy_residual.LogTerm)
    (hlen : prior.val.length + remaining.val.length < Usize.max) :
    policy_log_bound.ratio_remainder_loop remaining prior 0#usize ⦃ result =>
      result.val = prior.val ++ remaining.val ⦄ := by
  unfold policy_log_bound.ratio_remainder_loop
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec policy_residual.LogTerm × Std.Usize => remaining.val.length - s.2.val)
    (inv := fun s => s.2.val ≤ remaining.val.length ∧
      s.1.val = prior.val ++ remaining.val.take s.2.val)
  · rintro ⟨output, index⟩ ⟨hile, houtput⟩
    dsimp only at *
    unfold policy_log_bound.ratio_remainder_loop.body
    by_cases hlt : index < alloc.vec.Vec.len remaining
    · rw [ite_eq_left hlt]
      have hi : index.val < remaining.val.length := by simpa [alloc.vec.Vec.len] using hlt
      rw [alloc.vec.Vec.index_slice_index,
        eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec remaining index hi)]
      simp only [ok_bind, log_term_clone_eq]
      apply WP.spec_bind (alloc.vec.Vec.push_spec output (remaining.val[index.val]'hi)
        (by rw [houtput, List.length_append, List.length_take]; omega))
      intro next hnext
      apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
      intro index1 hindex1
      have hv : index1.val = index.val + 1 := by simpa using hindex1
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [hnext, houtput, hv, List.take_succ_eq_append_getElem hi, List.append_assoc]
    · rw [ite_eq_right hlt, spec_ok]
      have hend : index.val = remaining.val.length := by
        have : ¬index.val < remaining.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      simpa only [hend, List.take_length] using houtput
  · simp

theorem expanded_append_list (left right : List policy_residual.LogTerm) (env : Std.Usize → ℚ) :
    expanded (left ++ right) env = expanded left env + expanded right env := by
  induction right using List.reverseRecOn with
  | nil => simp [expanded]
  | append_singleton right term ih =>
    rw [← List.append_assoc, expanded_append, ih, expanded_append]
    ring

def normalizedCoefficientCap (target : policy_residual.PolicyResidual)
    (ratios : Slice policy_log_bound.LogRatioWitness) (N : Nat) : Nat :=
  comparisonCoefficientCap target N ratios.val.length + N

structure NormalizedShape (target : policy_residual.PolicyResidual)
    (ratios : Slice policy_log_bound.LogRatioWitness) (N F : Nat)
    (output : policy_residual.PolicyResidual) : Prop where
  scalar : output.scalar = target.scalar
  length : output.logarithms.val.length ≤ target.logarithms.val.length + ratios.val.length
  logarithms : ∀ term ∈ output.logarithms.val,
    QWF term.coefficient ∧ qLimbs term.coefficient ≤ normalizedCoefficientCap target ratios N ∧
    ScalarExprWF term.argument ∧ expressionCost 0 term.argument ≤ F

def RatioResidualResult (state : Slice Std.Usize) (target : policy_residual.PolicyResidual)
    (premises : Slice policy_invariant.StateConstraint) (bounds : Slice Bound)
    (ratios : Slice policy_log_bound.LogRatioWitness) (N F : Nat) :
    certificate.Verdict policy_residual.PolicyResidual → Prop
  | .Established output => NormalizedShape target ratios N F output ∧
      ∀ env, SourceHolds state premises bounds env → value output env = value target env
  | .Rejected _ | .Refuted _ _ _ => True

theorem ratio_remainder_spec (state : Slice Std.Usize) (target : policy_residual.PolicyResidual)
    (premises : Slice policy_invariant.StateConstraint) (bounds : Slice Bound)
    (ratios : Slice policy_log_bound.LogRatioWitness) (B C N F : Nat)
    (resources : RatioSourceResources state target premises bounds ratios B C N F)
    (reduction : policy_log_bound.RatioReduction)
    (prior : RatioPrefix state target premises bounds N F ratios.val.length reduction) :
    policy_log_bound.ratio_remainder target reduction ⦃ result =>
      RatioResidualResult state target premises bounds ratios N F result ⦄ := by
  unfold policy_log_bound.ratio_remainder
  apply WP.spec_bind (remaining_logarithms_spec target (alloc.vec.Vec.deref reduction.coefficients)
    (comparisonCoefficientCap target N ratios.val.length)
    (by simpa [alloc.vec.Vec.deref] using prior.length)
    (by simpa [alloc.vec.Vec.deref] using prior.coefficients)
    (by have := resources.total_length; omega))
  intro remaining hremaining
  cases remaining with
  | None => exact False.elim hremaining
  | Some remaining =>
    apply WP.spec_bind (ratio_remainder_loop_spec remaining reduction.logarithms
      (by have := prior.ratio_count; have := hremaining.length; have := resources.total_length; omega))
    intro output houtput
    simp only [expression_clone_eq, ok_bind, spec_ok, RatioResidualResult]
    have hlogs : ∀ term ∈ output.val,
        QWF term.coefficient ∧ qLimbs term.coefficient ≤ normalizedCoefficientCap target ratios N ∧
        ScalarExprWF term.argument ∧ expressionCost 0 term.argument ≤ F := by
      intro term hterm
      rw [houtput] at hterm
      rcases List.mem_append.mp hterm with hratio | horiginal
      · obtain ⟨hc, hcs, ha, has⟩ := prior.logarithms term hratio
        exact ⟨hc, by unfold normalizedCoefficientCap; omega, ha, has⟩
      · obtain ⟨hc, hcs⟩ := hremaining.coefficient_representation term horiginal
        obtain ⟨original, hmember, hargument⟩ := hremaining.arguments term horiginal
        exact ⟨hc, by unfold normalizedCoefficientCap; omega,
          by rw [hargument]; exact resources.arguments_wf original hmember,
          by rw [hargument]; exact resources.arguments_syntax original hmember⟩
    refine ⟨⟨rfl, ?_, hlogs⟩, ?_⟩
    · simp only [houtput, List.length_append]
      have := prior.ratio_count
      have := hremaining.length
      omega
    · intro env hsource
      rw [value_expanded { scalar := target.scalar, logarithms := output }
          resources.scalar_wf (fun term hterm => (hlogs term hterm).2.2.1) env,
        value_expanded target resources.scalar_wf resources.arguments_wf env, houtput,
        expanded_append_list, hremaining.value env]
      have h := prior.value env hsource
      simpa only [weightedPrefix, weightedCoefficients, alloc.vec.Vec.deref, Slice.from_val,
        add_assoc] using congrArg (fun x : ℝ => (expressionValue target.scalar env : ℝ) + x) h

/-- The extracted normalizer preserves the exact original residual, not merely a bound.
No independent ratio coordinate, coefficient reuse, or omitted remainder is admitted. -/
theorem log_ratio_residual_spec (state : Slice Std.Usize) (target : policy_residual.PolicyResidual)
    (premises : Slice policy_invariant.StateConstraint) (bounds : Slice Bound)
    (ratios : Slice policy_log_bound.LogRatioWitness) (B C N F : Nat)
    (resources : RatioSourceResources state target premises bounds ratios B C N F)
    (capacities : ∀ witness ∈ ratios.val,
      RatioProofCapacity state.val.length premises.val.length B C witness) :
    policy_log_bound.log_ratio_residual state target premises bounds ratios ⦃ result =>
      RatioResidualResult state target premises bounds ratios N F result ⦄ := by
  have hlen : target.logarithms.val.length < Usize.max := by have := resources.total_length; omega
  have hinitial : target.logarithms.val.length * (N + 1) ≤
      comparisonCoefficientCap target N ratios.val.length := by
    unfold comparisonCoefficientCap
    omega
  unfold policy_log_bound.log_ratio_residual
  apply WP.spec_bind (grouped_coefficients_spec target N resources.coefficients hlen
    (by have := resources.coefficient_arithmetic; omega))
  intro coefficients hcoefficients
  unfold policy_log_bound.log_ratio_residual_loop
  apply loop.spec_decr_nat
    (measure := fun s : policy_log_bound.RatioReduction × Std.Usize => ratios.val.length - s.2.val)
    (inv := fun s => s.2.val ≤ ratios.val.length ∧
      RatioPrefix state target premises bounds N F s.2.val s.1)
  · rintro ⟨reduction, index⟩ ⟨hile, hprefix⟩
    dsimp only at *
    unfold policy_log_bound.log_ratio_residual_loop.body
    by_cases hlt : index < Slice.len ratios
    · rw [ite_eq_left hlt]
      have hi : index.val < ratios.val.length := by simpa [Slice.len] using hlt
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec ratios index hi), ok_bind]
      apply WP.spec_bind (apply_log_ratio_spec state target premises bounds ratios
        (ratios.val[index.val]'hi) B C N F index.val resources (List.getElem_mem hi) hi reduction hprefix
        (capacities _ (List.getElem_mem hi)))
      intro result hresult
      cases result with
      | Rejected reason => simp [RatioResidualResult]
      | Refuted kind loc violation => simp [RatioResidualResult]
      | Established next =>
        apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize)
          (by have := resources.total_length; simp; omega))
        intro index1 hindex1
        have hv : index1.val = index.val + 1 := by simpa using hindex1
        rw [spec_ok]
        dsimp only
        exact ⟨⟨by omega, by simpa only [hv, RatioStepResult] using hresult⟩, by omega⟩
    · rw [ite_eq_right hlt]
      have hend : index.val = ratios.val.length := by
        have : ¬index.val < ratios.val.length := by simpa [Slice.len] using hlt
        omega
      apply WP.spec_bind (ratio_remainder_spec state target premises bounds ratios B C N F
        resources reduction (by simpa only [hend] using hprefix))
      intro result hresult
      simpa only [spec_ok] using hresult
  · refine ⟨by simp, hcoefficients.1, hcoefficients.2.1, by simp, by simp, ?_⟩
    intro env _
    have h := initial_coefficients_value target coefficients.val resources.scalar_wf
      resources.arguments_wf hcoefficients.2.2 env
    rw [value_expanded _ resources.scalar_wf resources.arguments_wf env] at h
    change expanded [] env + weightedCoefficients target.logarithms.val coefficients.val env =
      expanded target.logarithms.val env
    have hempty : expanded [] env = 0 := by simp [expanded]
    rw [hempty, zero_add]
    linarith

end SemArb.Realization.PolicyLogRatio
