import SemArb.Realization.PolicyLogBoundBase
import SemArb.Realization.PolicyLogComparisonArithmetic

/-! Refinement of source-supported comparisons between original logarithm arguments. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace SemArb.Realization.PolicyLogComparison

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.LinearKernel
open SemArb.Realization.PolicyOperator SemArb.Realization.PolicyInvariant
open SemArb.Realization.PolicyResidual SemArb.Realization.PolicySourceBellman
open SemArb.Realization.PolicyResidualImplication
open SemArb.Realization.PolicyState SemArb.Realization.PolicyStateCost
open SemArb.Realization.PolicyLogBound
open scoped BigOperators

attribute [local instance] Classical.propDecidable

noncomputable def originalCoefficient (terms : List policy_residual.LogTerm) (index : Nat) : ℚ :=
  if hi : index < terms.length then
    if ∃ earlier, earlier < index ∧ argumentAt terms earlier = argumentAt terms index then 0
    else coefficientSum terms (terms[index]'hi).argument terms.length
  else 0

noncomputable def originalLog (terms : List policy_residual.LogTerm)
    (env : Std.Usize → ℚ) (index : Nat) : ℝ :=
  if hi : index < terms.length then
    Real.log (expressionValue (terms[index]'hi).argument env : ℝ)
  else 0

def coefficientAtIndex (coefficients : List num.Q) (index : Nat) : ℚ :=
  absQ (coefficients.getD index .Zero)

noncomputable def weightedCoefficients (terms : List policy_residual.LogTerm)
    (coefficients : List num.Q) (env : Std.Usize → ℚ) : ℝ :=
  ∑ index ∈ Finset.range terms.length,
    (coefficientAtIndex coefficients index : ℝ) * originalLog terms env index

theorem originalLog_eq_raw (terms : List policy_residual.LogTerm)
    (hwf : LogArgumentsWF terms) (env : Std.Usize → ℚ) (index : Nat) :
    originalLog terms env index = rawLogValue terms hwf env index := by
  by_cases hi : index < terms.length
  · simp [originalLog, rawLogValue, hi, expressionValue, hwf _ (List.getElem_mem hi)]
  · simp [originalLog, rawLogValue, hi]

theorem originalCoefficient_term (terms : List policy_residual.LogTerm)
    (hwf : LogArgumentsWF terms) (env : Std.Usize → ℚ) (index : Nat) :
    (originalCoefficient terms index : ℝ) * originalLog terms env index =
      groupedTerm terms hwf env index := by
  by_cases hi : index < terms.length
  · simp only [originalCoefficient, originalLog, groupedTerm, hi, ↓reduceDIte]
    split_ifs <;>
      simp [expressionValue, hwf _ (List.getElem_mem hi)]
  · simp [originalCoefficient, originalLog, groupedTerm, hi]

theorem initial_coefficients_value (target : policy_residual.PolicyResidual)
    (coefficients : List num.Q) (hscalar : ScalarExprWF target.scalar)
    (harguments : LogArgumentsWF target.logarithms.val)
    (hcoefficients : ∀ index, index < target.logarithms.val.length →
      coefficientAtIndex coefficients index = originalCoefficient target.logarithms.val index)
    (env : Std.Usize → ℚ) :
    (expressionValue target.scalar env : ℝ) +
      weightedCoefficients target.logarithms.val coefficients env = value target env := by
  have hsum : weightedCoefficients target.logarithms.val coefficients env =
      groupedPrefix target.logarithms.val harguments env target.logarithms.val.length := by
    unfold weightedCoefficients groupedPrefix
    apply Finset.sum_congr rfl
    intro index hindex
    rw [hcoefficients index (Finset.mem_range.mp hindex)]
    exact originalCoefficient_term target.logarithms.val harguments env index
  rw [hsum]
  rw [← residualValue_eq_value target hscalar harguments env]
  simp [residualValue, expressionValue, hscalar]

def CoefficientsWF (coefficients : List num.Q) (K : Nat) : Prop :=
  ∀ coefficient ∈ coefficients, QWF coefficient ∧ qLimbs coefficient ≤ K

theorem coefficients_mono (coefficients : List num.Q) (A B : Nat)
    (hwf : CoefficientsWF coefficients A) (hle : A ≤ B) : CoefficientsWF coefficients B := by
  intro coefficient hmember
  exact ⟨(hwf coefficient hmember).1, le_trans (hwf coefficient hmember).2 hle⟩

theorem coefficients_set (coefficients : List num.Q) (index : Nat) (coefficient : num.Q)
    (K : Nat) (hwf : CoefficientsWF coefficients K)
    (hc : QWF coefficient) (hsize : qLimbs coefficient ≤ K) :
    CoefficientsWF (coefficients.set index coefficient) K := by
  intro value hmember
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmember
  simp only [List.getElem_set]
  split
  · exact ⟨hc, hsize⟩
  · exact hwf _ (List.getElem_mem (by simpa using hj))

theorem coefficient_set (coefficients : List num.Q) (index : Nat) (coefficient : num.Q)
    (j : Nat) (hj : j < coefficients.length) :
    coefficientAtIndex (coefficients.set index coefficient) j =
      if j = index then absQ coefficient else coefficientAtIndex coefficients j := by
  unfold coefficientAtIndex
  rw [List.getD_eq_getElem (coefficients.set index coefficient) .Zero (by simpa using hj),
    List.getD_eq_getElem coefficients .Zero hj, List.getElem_set]
  split <;> simp_all [eq_comm]

theorem double_set_accounting (terms : List policy_residual.LogTerm)
    (coefficients : List num.Q) (numerator denominator : Nat) (left right : num.Q)
    (amount : ℚ) (env : Std.Usize → ℚ)
    (hlen : coefficients.length = terms.length)
    (hn : numerator < terms.length) (hd : denominator < terms.length)
    (hne : numerator ≠ denominator)
    (hleft : absQ left = coefficientAtIndex coefficients numerator - amount)
    (hright : absQ right = coefficientAtIndex coefficients denominator + amount) :
    weightedCoefficients terms ((coefficients.set numerator left).set denominator right) env =
      weightedCoefficients terms coefficients env -
        (amount : ℝ) * (originalLog terms env numerator - originalLog terms env denominator) := by
  have hpoint : ∀ index, index < terms.length →
      (coefficientAtIndex ((coefficients.set numerator left).set denominator right) index : ℝ) =
        consumeCoefficient (fun i => (coefficientAtIndex coefficients i : ℝ))
          numerator denominator amount index := by
    intro index hi
    rw [coefficient_set _ denominator right index (by simpa [hlen] using hi),
      coefficient_set coefficients numerator left index (by omega)]
    by_cases hd' : index = denominator
    · subst index
      simp [consumeCoefficient, Ne.symm hne, hright]
    · by_cases hn' : index = numerator
      · subst index
        simp [consumeCoefficient, hd', hleft]
      · simp [consumeCoefficient, hn', hd']
  unfold weightedCoefficients
  calc
    _ = ∑ index ∈ Finset.range terms.length,
        consumeCoefficient (fun i => (coefficientAtIndex coefficients i : ℝ))
          numerator denominator amount index * originalLog terms env index := by
      apply Finset.sum_congr rfl
      intro index hindex
      rw [hpoint index (Finset.mem_range.mp hindex)]
    _ = _ := consume_accounting (fun i => (coefficientAtIndex coefficients i : ℝ))
      (originalLog terms env) terms.length numerator denominator amount hn hd hne

def ComparisonRepresentation (N : Nat) (witness : policy_log_bound.LogComparisonWitness) : Prop :=
  PosQWF witness.coefficient ∧ posQLimbs witness.coefficient ≤ N ∧
  PosQWF witness.ratio ∧ posQLimbs witness.ratio ≤ N ∧
  QWF witness.denominator_floor ∧ qLimbs witness.denominator_floor ≤ N

def ComparisonIndices (target : policy_residual.PolicyResidual)
    (witness : policy_log_bound.LogComparisonWitness) : Prop :=
  witness.numerator.val < target.logarithms.val.length ∧
  witness.denominator.val < target.logarithms.val.length ∧
  witness.numerator ≠ witness.denominator ∧
  (¬∃ earlier, earlier < witness.numerator.val ∧
    argumentAt target.logarithms.val earlier = argumentAt target.logarithms.val witness.numerator.val) ∧
  (¬∃ earlier, earlier < witness.denominator.val ∧
    argumentAt target.logarithms.val earlier = argumentAt target.logarithms.val witness.denominator.val)

def originalArgument (target : policy_residual.PolicyResidual) (index : Std.Usize) : Expression :=
  match target.logarithms.val[index.val]? with
  | some term => term.argument
  | none => .Const .Zero

def SourceHolds (state : Slice Std.Usize) (premises : Slice policy_invariant.StateConstraint)
    (bounds : Slice Bound) (env : Std.Usize → ℚ) : Prop :=
  PolicyInterval.BoxContains bounds env ∧
    ∀ j, j < premises.val.length → 0 ≤ constraintValue state.val (constraintAt premises j) env

def ComparisonSupport (state : Slice Std.Usize) (target : policy_residual.PolicyResidual)
    (premises : Slice policy_invariant.StateConstraint) (bounds : Slice Bound)
    (witness : policy_log_bound.LogComparisonWitness) : certificate.Verdict Unit → Prop
  | .Established _ => ComparisonIndices target witness ∧
      0 < absQ witness.denominator_floor ∧
      ∀ env, SourceHolds state premises bounds env →
        absQ witness.denominator_floor ≤ expressionValue (originalArgument target witness.denominator) env ∧
        absPosQ witness.ratio * expressionValue (originalArgument target witness.denominator) env ≤
          expressionValue (originalArgument target witness.numerator) env
  | .Rejected _ | .Refuted _ _ _ => True

def comparisonExpression (numerator denominator : Expression) (ratio : num.Q) : Expression :=
  .Add numerator (.Neg (.Mul (.Const ratio) denominator))

theorem comparison_represents (numerator denominator : Expression) (ratio : num.Q)
    (hn : ScalarExprWF numerator) (hd : ScalarExprWF denominator) (hr : QWF ratio) :
    Represents (comparisonExpression numerator denominator ratio)
      (fun env => expressionValue numerator env - absQ ratio * expressionValue denominator env) :=
  represents_subtract numerator (.Mul (.Const ratio) denominator) _ _
    (expression_represents numerator hn)
    (FeeExpression.represents_multiply (.Const ratio) denominator _ _
      (FeeExpression.represents_constant ratio hr) (expression_represents denominator hd))

theorem comparison_cost (numerator denominator : Expression) (ratio : num.Q) (B F R N : Nat)
    (hnf : formLimbCap numerator ≤ F) (hdf : formLimbCap denominator ≤ F)
    (hnr : remainderCost B numerator ≤ R) (hdr : remainderCost B denominator ≤ R)
    (hr : qLimbs ratio ≤ N) :
    formLimbCap (comparisonExpression numerator denominator ratio) ≤ 2 * F + N + 2 ∧
    remainderCost B (comparisonExpression numerator denominator ratio) ≤ 2 * R + N + 6 := by
  simp only [comparisonExpression, formLimbCap, remainderCost]
  omega

def comparisonCoefficientCap (target : policy_residual.PolicyResidual) (N count : Nat) : Nat :=
  target.logarithms.val.length * (N + 1) + count * (N + 1)

def comparisonScalarStep (N : Nat) (terms : Std.U64) : Nat := N + endpointStorage N terms + 2

/-- The reduction and every remaining logarithm obtain storage from original lists,
source syntax and witness numbers. None of these fields assumes a computed AST bound. -/
structure ComparisonSourceResources (state : Slice Std.Usize) (target : policy_residual.PolicyResidual)
    (premises : Slice policy_invariant.StateConstraint) (bounds : Slice Bound)
    (comparisons : Slice policy_log_bound.LogComparisonWitness)
    (logarithms : Slice policy_log_bound.LogBoundWitness) (terms : Std.U64)
    (B C L N F R : Nat) : Prop where
  support : SupportResources state premises bounds B C
  scalar_wf : ScalarExprWF target.scalar
  arguments_wf : LogArgumentsWF target.logarithms.val
  coefficients : ∀ term ∈ target.logarithms.val, QWF term.coefficient ∧ qLimbs term.coefficient ≤ N
  argument_form : ∀ term ∈ target.logarithms.val, formLimbCap term.argument ≤ F
  argument_remainder : ∀ term ∈ target.logarithms.val, remainderCost B term.argument ≤ R
  comparison_witnesses : ∀ witness ∈ comparisons.val, ComparisonRepresentation N witness ∧
    ImplicationProofResources B witness.floor_proof ∧ ImplicationProofResources B witness.comparison_proof
  logarithm_witnesses : ∀ witness ∈ logarithms.val,
    WitnessRepresentation L witness ∧ WitnessProofResources B witness
  logarithm_length : target.logarithms.val.length < Usize.max
  comparison_length : comparisons.val.length < Usize.max
  witness_length : logarithms.val.length < Usize.max
  reduced_coefficient_capacity : comparisonCoefficientCap target N comparisons.val.length ≤ L
  number_capacity : N ≤ L
  floor_form : F + 2 ≤ B
  floor_remainder : R + L + 5 ≤ C
  comparison_form : 2 * F + N + 2 ≤ B
  comparison_remainder : 2 * R + N + 6 ≤ C
  lower_form : formLimbCap target.scalar + comparisons.val.length +
    target.logarithms.val.length * (target.logarithms.val.length * (L + 1) + slopeStorage L terms + F + 4) ≤ B
  lower_remainder : remainderCost B target.scalar +
    comparisons.val.length * comparisonScalarStep N terms +
    target.logarithms.val.length *
      (R + 2 * (target.logarithms.val.length * (L + 1)) + endpointStorage L terms + 2 * slopeStorage L terms + 10) ≤ C
  reduction_arithmetic : 2 * (L + N + 1) + 4 < Usize.max
  ratio_logarithm : 1024 * Logarithm.logStorage N terms.val + 4096 < Usize.max
  ratio_contribution : 2 * (N + endpointStorage N terms) + 4 < Usize.max
  lower_coefficients : 2 * (target.logarithms.val.length * (L + 1) + L + 1) + 4 < Usize.max
  lower_logarithm : 1024 * Logarithm.logStorage L terms.val + 4096 < Usize.max
  lower_contribution :
    2 * (target.logarithms.val.length * (L + 1) + slopeStorage L terms) + 4 < Usize.max

theorem comparison_indices_valid_spec (target : policy_residual.PolicyResidual)
    (witness : policy_log_bound.LogComparisonWitness)
    (hlen : target.logarithms.val.length < Usize.max) :
    policy_log_bound.comparison_indices_valid target witness ⦃ valid =>
      valid = true ↔ ComparisonIndices target witness ⦄ := by
  unfold policy_log_bound.comparison_indices_valid
  by_cases hn : witness.numerator >= alloc.vec.Vec.len target.logarithms
  · rw [ite_eq_left hn, spec_ok]
    have hn' : target.logarithms.val.length ≤ witness.numerator.val := by
      simpa [alloc.vec.Vec.len] using hn
    simp [ComparisonIndices, not_lt.mpr hn']
  · rw [ite_eq_right hn]
    have hn' : witness.numerator.val < target.logarithms.val.length := by
      simpa [alloc.vec.Vec.len] using lt_of_not_ge hn
    by_cases hd : witness.denominator >= alloc.vec.Vec.len target.logarithms
    · rw [ite_eq_left hd, spec_ok]
      have hd' : target.logarithms.val.length ≤ witness.denominator.val := by
        simpa [alloc.vec.Vec.len] using hd
      simp [ComparisonIndices, not_lt.mpr hd']
    · rw [ite_eq_right hd]
      have hd' : witness.denominator.val < target.logarithms.val.length := by
        simpa [alloc.vec.Vec.len] using lt_of_not_ge hd
      by_cases heq : witness.numerator = witness.denominator
      · simp [heq, ComparisonIndices]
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
          simp [ComparisonIndices, hseen]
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
          cases earlier <;> simp_all [ComparisonIndices, alloc.vec.Vec.deref]

theorem log_comparison_expression_eq (numerator denominator : Expression) (ratio : num.PosQ) :
    policy_log_bound.log_comparison_expression numerator denominator ratio =
      ok (comparisonExpression numerator denominator (.Of .Pos ratio)) := by
  simp [policy_log_bound.log_comparison_expression, num.PosQ.to_q, posQ_clone_eq,
    constant_expression_eq, FeeExpression.multiply_expression_eq, subtract_expression_eq,
    comparisonExpression]

def ComparisonConstantResult (witness : policy_log_bound.LogComparisonWitness)
    (N : Nat) (terms : Std.U64) : opt.Opt num.Q → Prop
  | .None => True
  | .Some constant => QWF constant ∧ qLimbs constant ≤ N + endpointStorage N terms ∧
      (absQ constant : ℝ) ≤ (absPosQ witness.coefficient : ℝ) * Real.log (absPosQ witness.ratio : ℝ)

theorem log_comparison_constant_spec (witness : policy_log_bound.LogComparisonWitness)
    (terms : Std.U64) (N : Nat) (hw : ComparisonRepresentation N witness)
    (hlog : 1024 * Logarithm.logStorage N terms.val + 4096 < Usize.max)
    (hcap : 2 * (N + endpointStorage N terms) + 4 < Usize.max) :
    policy_log_bound.log_comparison_constant witness terms ⦃ result =>
      ComparisonConstantResult witness N terms result ⦄ := by
  obtain ⟨hc, hcs, hr, hrs, _⟩ := hw
  unfold policy_log_bound.log_comparison_constant
  apply WP.spec_bind (posQ_to_q_spec witness.ratio hr)
  rintro ratio ⟨hrv, hrw, hrsize⟩
  apply WP.spec_bind (Logarithm.log_interval_spec ratio terms N hrw (by omega) hlog)
  intro result hresult
  cases result with
  | None => simp [ComparisonConstantResult]
  | Some interval =>
    obtain ⟨_, hiwf, hibounds, hils, _⟩ := hresult
    apply WP.spec_bind (posQ_to_q_spec witness.coefficient hc)
    rintro coefficient ⟨hcv, hcw, hcsize⟩
    apply WP.spec_bind (q_mul_spec coefficient interval.lower hcw hiwf.1 (by
      have : qLimbs interval.lower ≤ endpointStorage N terms := hils
      omega))
    rintro product ⟨hproduct, hpw, hps⟩
    rw [spec_ok]
    refine ⟨hpw, by have : qLimbs interval.lower ≤ endpointStorage N terms := hils; omega, ?_⟩
    rw [hproduct, hcv]
    push_cast
    have hpositive : (0 : ℝ) < (absPosQ witness.coefficient : ℝ) := by
      exact_mod_cast absPosQ_pos witness.coefficient hc
    exact mul_le_mul_of_nonneg_left (by simpa [hrv] using hibounds.1) (le_of_lt hpositive)

def RemaindersResult (numerator denominator : num.Q) (coefficient : num.PosQ)
    (K N : Nat) : opt.Opt (num.Q × num.Q) → Prop
  | .None => True
  | .Some (left, right) =>
      QWF left ∧ qLimbs left ≤ K + N + 1 ∧ QWF right ∧ qLimbs right ≤ K + N + 1 ∧
      absQ left = absQ numerator - absPosQ coefficient ∧
      absQ right = absQ denominator + absPosQ coefficient ∧
      0 < absQ numerator ∧ absQ denominator < 0 ∧
      0 ≤ absQ left ∧ absQ right ≤ 0

theorem comparison_remainders_spec (numerator denominator : num.Q) (coefficient : num.PosQ)
    (K N : Nat) (hn : QWF numerator) (hd : QWF denominator) (hc : PosQWF coefficient)
    (hns : qLimbs numerator ≤ K) (hds : qLimbs denominator ≤ K)
    (hcs : posQLimbs coefficient ≤ N) (hcap : 2 * (K + N) + 4 < Usize.max) :
    policy_log_bound.comparison_remainders numerator denominator coefficient ⦃ result =>
      RemaindersResult numerator denominator coefficient K N result ⦄ := by
  unfold policy_log_bound.comparison_remainders
  apply WP.spec_bind (q_is_positive_spec numerator hn)
  intro positive hpositive
  cases positive with
  | false => simp [RemaindersResult]
  | true =>
    simp only [↓reduceIte]
    apply WP.spec_bind (q_is_negative_spec denominator hd)
    intro negative hnegative
    cases negative with
    | false => simp [RemaindersResult]
    | true =>
      simp only [↓reduceIte]
      apply WP.spec_bind (posQ_to_q_spec coefficient hc)
      rintro amount ⟨hav, haw, has⟩
      apply WP.spec_bind (q_sub_spec numerator amount hn haw (by omega))
      rintro left ⟨hlv, hlw, hls⟩
      apply WP.spec_bind (q_add_spec denominator amount hd haw (by omega))
      rintro right ⟨hrv, hrw, hrs⟩
      apply WP.spec_bind (q_is_negative_spec left hlw)
      intro badLeft hbadLeft
      cases badLeft with
      | true => simp [RemaindersResult]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        apply WP.spec_bind (q_is_positive_spec right hrw)
        intro badRight hbadRight
        cases badRight with
        | true => simp [RemaindersResult]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, spec_ok, RemaindersResult]
          refine ⟨hlw, by omega, hrw, by omega, by simpa [hav] using hlv,
            by simpa [hav] using hrv, hpositive.mp rfl, hnegative.mp rfl, ?_, ?_⟩
          · exact le_of_not_gt (fun h => Bool.false_ne_true (hbadLeft.mpr h))
          · exact le_of_not_gt (fun h => Bool.false_ne_true (hbadRight.mpr h))

theorem check_log_comparison_support_spec (state : Slice Std.Usize)
    (target : policy_residual.PolicyResidual) (premises : Slice policy_invariant.StateConstraint)
    (bounds : Slice Bound) (comparisons : Slice policy_log_bound.LogComparisonWitness)
    (logarithms : Slice policy_log_bound.LogBoundWitness) (terms : Std.U64)
    (witness : policy_log_bound.LogComparisonWitness) (B C L N F R : Nat)
    (resources : ComparisonSourceResources state target premises bounds comparisons logarithms
      terms B C L N F R) (hw : witness ∈ comparisons.val)
    (hcapacity : ComparisonProofCapacity state.val.length premises.val.length B C witness) :
    policy_log_bound.check_log_comparison_support state target premises bounds witness
      ⦃ result => ComparisonSupport state target premises bounds witness result ⦄ := by
  obtain ⟨hrepresentation, hfloorProof, hcomparisonProof⟩ := resources.comparison_witnesses witness hw
  obtain ⟨_hc, _hcs, hratio, hratioSize, hfloor, hfloorSize⟩ := hrepresentation
  unfold policy_log_bound.check_log_comparison_support
  apply WP.spec_bind (comparison_indices_valid_spec target witness resources.logarithm_length)
  intro valid hvalid
  cases valid with
  | false => simp [ComparisonSupport]
  | true =>
    simp only [↓reduceIte]
    have hindices := hvalid.mp rfl
    have hn := hindices.1
    have hd := hindices.2.1
    have hnmember := List.getElem_mem hn
    have hdmember := List.getElem_mem hd
    rw [alloc.vec.Vec.index_slice_index,
      eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec target.logarithms witness.denominator hd)]
    simp only [ok_bind]
    apply WP.spec_bind (check_argument_floor_spec state
      (target.logarithms.val[witness.denominator.val]'hd).argument premises bounds
      witness.denominator_floor witness.floor_proof B C
      (resources.arguments_wf _ hdmember) hfloor
      (le_trans (Nat.add_le_add_right (resources.argument_form _ hdmember) 2) resources.floor_form)
      (by
        have := resources.argument_remainder _ hdmember
        have := resources.floor_remainder
        have := resources.number_capacity
        omega)
      resources.support hfloorProof hcapacity.1)
    intro checked hchecked
    cases checked with
    | Rejected reason => simp [ComparisonSupport]
    | Refuted kind location violation => simp [ComparisonSupport]
    | Established checked =>
      rw [alloc.vec.Vec.index_slice_index,
        eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec target.logarithms witness.numerator hn)]
      simp only [ok_bind, log_comparison_expression_eq]
      let numerator := (target.logarithms.val[witness.numerator.val]'hn).argument
      let denominator := (target.logarithms.val[witness.denominator.val]'hd).argument
      let ratio : num.Q := .Of .Pos witness.ratio
      have hrw : QWF ratio := hratio
      have hrs : qLimbs ratio ≤ N := hratioSize
      have hrep := comparison_represents numerator denominator ratio
        (resources.arguments_wf _ hnmember) (resources.arguments_wf _ hdmember) hrw
      obtain ⟨hform, hcost⟩ := comparison_cost numerator denominator ratio B F R N
        (resources.argument_form _ hnmember) (resources.argument_form _ hdmember)
        (resources.argument_remainder _ hnmember) (resources.argument_remainder _ hdmember) hrs
      have hformB := le_trans hform resources.comparison_form
      apply WP.spec_bind (state_form_storage_spec state (comparisonExpression numerator denominator ratio)
        B hrep.1 resources.support.state_length (by
          have := resources.support.arithmetic
          have := resources.support.coefficient_capacity
          omega))
      rintro claim ⟨hclaim, hclaimCost⟩
      have hc := formRep_mono state.val (expressionValue (comparisonExpression numerator denominator ratio))
        (formLimbCap (comparisonExpression numerator denominator ratio)) B claim hclaim hformB
      refine spec_mono (check_implication_spec state claim premises bounds witness.comparison_proof
        B C hc.2.1 resources.support.premises_wf
        (le_trans hclaimCost (le_trans hcost resources.comparison_remainder))
        resources.support.premises_cost resources.support.bounds_representation hcomparisonProof
        resources.support.state_length resources.support.premise_length resources.support.bounds_length
        resources.support.coefficient_capacity resources.support.remainder_capacity
        hcapacity.2.1 hcapacity.2.2) ?_
      intro result hresult
      cases result with
      | Rejected reason => trivial
      | Refuted kind location violation => trivial
      | Established checked =>
        refine ⟨hindices, hchecked.1, ?_⟩
        rintro env ⟨hbox, hpremises⟩
        have hnonnegative := hresult env hbox hpremises
        rw [hc.2.2 env, represents_value _ _ hrep env] at hnonnegative
        constructor
        · simpa only [originalArgument, List.getElem?_eq_getElem hd] using hchecked.2 env hbox hpremises
        · simpa only [originalArgument, List.getElem?_eq_getElem hn, List.getElem?_eq_getElem hd,
            numerator, denominator, ratio, absQ, absSignQ, one_mul] using sub_nonneg.mp hnonnegative

def GroupedCoefficients (target : policy_residual.PolicyResidual) (N count : Nat)
    (coefficients : alloc.vec.Vec num.Q) : Prop :=
  coefficients.val.length = count ∧
  CoefficientsWF coefficients.val (comparisonCoefficientCap target N 0) ∧
  ∀ index, index < count →
    coefficientAtIndex coefficients.val index = originalCoefficient target.logarithms.val index

theorem grouped_coefficients_spec (target : policy_residual.PolicyResidual) (N : Nat)
    (hwf : ∀ term ∈ target.logarithms.val, QWF term.coefficient ∧ qLimbs term.coefficient ≤ N)
    (hlen : target.logarithms.val.length < Usize.max)
    (hcap : 2 * (target.logarithms.val.length * (N + 1) + N + 1) + 4 < Usize.max) :
    policy_log_bound.grouped_coefficients target ⦃ coefficients =>
      GroupedCoefficients target N target.logarithms.val.length coefficients ⦄ := by
  unfold policy_log_bound.grouped_coefficients policy_log_bound.grouped_coefficients_loop
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec num.Q × Std.Usize => target.logarithms.val.length - s.2.val)
    (inv := fun s => s.2.val ≤ target.logarithms.val.length ∧ GroupedCoefficients target N s.2.val s.1)
  · rintro ⟨coefficients, index⟩ ⟨hile, hcoefficients⟩
    dsimp only at *
    unfold policy_log_bound.grouped_coefficients_loop.body
    by_cases hlt : index < alloc.vec.Vec.len target.logarithms
    · rw [ite_eq_left hlt]
      have hi : index.val < target.logarithms.val.length := by simpa [alloc.vec.Vec.len] using hlt
      apply WP.spec_bind (earlier_argument_spec (alloc.vec.Vec.deref target.logarithms) index
        (by simpa [alloc.vec.Vec.deref] using hi) (by simpa [alloc.vec.Vec.deref] using hlen))
      intro earlier hearlier
      have hderef : (alloc.vec.Vec.deref target.logarithms).val = target.logarithms.val := by
        simp [alloc.vec.Vec.deref]
      simp only [hderef] at hearlier
      have hnext : (if earlier then num.Q.zero else
          policy_residual.argument_coefficient (alloc.vec.Vec.deref target.logarithms) index) ⦃ value =>
          QWF value ∧ qLimbs value ≤ comparisonCoefficientCap target N 0 ∧
          absQ value = originalCoefficient target.logarithms.val index.val ⦄ := by
        cases earlier with
        | true =>
          have hseen := hearlier.mp rfl
          simp [num.Q.zero, spec_ok, QWF, qLimbs, comparisonCoefficientCap,
            originalCoefficient, hi, hseen, absQ]
        | false =>
          have hfirst : ¬∃ j, j < index.val ∧
              argumentAt target.logarithms.val j = argumentAt target.logarithms.val index.val :=
            fun h => Bool.false_ne_true (hearlier.mpr h)
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine spec_mono (argument_coefficient_spec (alloc.vec.Vec.deref target.logarithms)
            index N (by simpa [alloc.vec.Vec.deref] using hi)
            (by simpa [alloc.vec.Vec.deref] using hlen)
            (by simpa [alloc.vec.Vec.deref] using hwf)
            (by simpa [alloc.vec.Vec.deref] using hcap)) ?_
          rintro coefficient ⟨hcw, hcv, hcs⟩
          exact ⟨hcw, by simpa [comparisonCoefficientCap, hderef] using hcs,
            by simpa [originalCoefficient, hi, hfirst, hderef] using hcv⟩
      apply WP.spec_bind hnext
      rintro coefficient ⟨hcw, hcs, hcv⟩
      apply WP.spec_bind (alloc.vec.Vec.push_spec coefficients coefficient (by
        have := hcoefficients.1
        omega))
      intro next hpush
      apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
      intro index1 hindex1
      have hv : index1.val = index.val + 1 := by simpa using hindex1
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_, ?_, ?_⟩, by omega⟩
      · simp [hpush, hcoefficients.1, hv]
      · intro q hq
        rw [hpush] at hq
        rcases List.mem_append.mp hq with hbefore | hlast
        · exact hcoefficients.2.1 q hbefore
        · simp only [List.mem_singleton] at hlast
          subst q
          exact ⟨hcw, hcs⟩
      · intro j hj
        have hj' : j < index.val + 1 := by simpa [hv] using hj
        by_cases hlast : j = index.val
        · subst j
          simpa [coefficientAtIndex, hpush, ← hcoefficients.1] using hcv
        · have hbefore : j < coefficients.val.length := by have := hcoefficients.1; omega
          have hsame : coefficientAtIndex next.val j = coefficientAtIndex coefficients.val j := by
            unfold coefficientAtIndex
            rw [hpush, List.getD_eq_getElem (coefficients.val ++ [coefficient]) .Zero (by simp; omega),
              List.getD_eq_getElem coefficients.val .Zero hbefore, List.getElem_append_left hbefore]
          rw [hsame]
          exact hcoefficients.2.2 j (by omega)
    · rw [ite_eq_right hlt, spec_ok]
      have hend : index.val = target.logarithms.val.length := by
        have : ¬index.val < target.logarithms.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      simpa only [hend] using hcoefficients
  · simp [GroupedCoefficients, CoefficientsWF]

noncomputable def expanded (terms : List policy_residual.LogTerm) (env : Std.Usize → ℚ) : ℝ :=
  ∑ index ∈ Finset.range terms.length, (rawCoefficient terms index : ℝ) * originalLog terms env index

theorem value_expanded (target : policy_residual.PolicyResidual)
    (hs : ScalarExprWF target.scalar) (ha : LogArgumentsWF target.logarithms.val)
    (env : Std.Usize → ℚ) :
    value target env = (expressionValue target.scalar env : ℝ) + expanded target.logarithms.val env := by
  rw [← residualValue_eq_value target hs ha env,
    residualValue_eq_expansion target hs ha env]
  simp only [expanded, expressionValue, dite_eq_left hs]
  simp_rw [originalLog_eq_raw target.logarithms.val ha env]

theorem expanded_append (terms : List policy_residual.LogTerm) (term : policy_residual.LogTerm)
    (env : Std.Usize → ℚ) :
    expanded (terms ++ [term]) env = expanded terms env +
      (absQ term.coefficient : ℝ) * Real.log (expressionValue term.argument env : ℝ) := by
  unfold expanded
  simp only [List.length_append, List.length_singleton]
  rw [Finset.sum_range_succ]
  have hprefix : (∑ index ∈ Finset.range terms.length,
      (rawCoefficient (terms ++ [term]) index : ℝ) * originalLog (terms ++ [term]) env index) =
      ∑ index ∈ Finset.range terms.length, (rawCoefficient terms index : ℝ) * originalLog terms env index := by
    apply Finset.sum_congr rfl
    intro index hindex
    have hi := Finset.mem_range.mp hindex
    have hi' : index < (terms ++ [term]).length := by simp; omega
    simp only [rawCoefficient, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi',
      originalLog, dite_eq_left hi, dite_eq_left hi', List.getElem_append_left hi]
  rw [hprefix]
  simp [rawCoefficient, originalLog]

noncomputable def weightedPrefix (terms : List policy_residual.LogTerm)
    (coefficients : List num.Q) (env : Std.Usize → ℚ) (count : Nat) : ℝ :=
  ∑ index ∈ Finset.range count,
    (coefficientAtIndex coefficients index : ℝ) * originalLog terms env index

structure RemainingPrefix (target : policy_residual.PolicyResidual) (coefficients : Slice num.Q)
    (K count : Nat) (output : alloc.vec.Vec policy_residual.LogTerm) : Prop where
  length : output.val.length ≤ count
  coefficient_representation : ∀ term ∈ output.val, QWF term.coefficient ∧ qLimbs term.coefficient ≤ K
  arguments : ∀ term ∈ output.val, ∃ original ∈ target.logarithms.val, term.argument = original.argument
  value : ∀ env, expanded output.val env = weightedPrefix target.logarithms.val coefficients.val env count

theorem remaining_logarithms_spec (target : policy_residual.PolicyResidual) (coefficients : Slice num.Q)
    (K : Nat) (hshape : coefficients.val.length = target.logarithms.val.length)
    (hwf : CoefficientsWF coefficients.val K) (hlen : target.logarithms.val.length < Usize.max) :
    policy_log_bound.remaining_logarithms target coefficients ⦃ result => match result with
      | .None => False
      | .Some output => RemainingPrefix target coefficients K target.logarithms.val.length output ⦄ := by
  unfold policy_log_bound.remaining_logarithms
  have hlength : Slice.len coefficients = alloc.vec.Vec.len target.logarithms :=
    UScalar.eq_of_val_eq (by simpa [Slice.len, alloc.vec.Vec.len] using hshape)
  simp only [hlength, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have hloop : policy_log_bound.remaining_logarithms_loop target.logarithms coefficients
      (alloc.vec.Vec.new policy_residual.LogTerm) 0#usize ⦃ output =>
      RemainingPrefix target coefficients K target.logarithms.val.length output ⦄ := by
    unfold policy_log_bound.remaining_logarithms_loop
    apply loop.spec_decr_nat
      (measure := fun s : alloc.vec.Vec policy_residual.LogTerm × Std.Usize =>
        target.logarithms.val.length - s.2.val)
      (inv := fun s => s.2.val ≤ target.logarithms.val.length ∧ RemainingPrefix target coefficients K s.2.val s.1)
    · rintro ⟨output, index⟩ ⟨hile, houtput⟩
      dsimp only at *
      unfold policy_log_bound.remaining_logarithms_loop.body
      by_cases hlt : index < alloc.vec.Vec.len target.logarithms
      · rw [ite_eq_left hlt]
        have hi : index.val < target.logarithms.val.length := by simpa [alloc.vec.Vec.len] using hlt
        have hic : index.val < coefficients.val.length := by omega
        rw [eq_ok_of_spec_eq (Slice.index_usize_spec coefficients index hic)]
        simp only [ok_bind]
        have hcoefficient := hwf _ (List.getElem_mem hic)
        apply WP.spec_bind (q_is_zero_spec (coefficients.val[index.val]'hic) hcoefficient.1)
        intro zero hzero
        have hindexValue : coefficientAtIndex coefficients.val index.val =
            absQ (coefficients.val[index.val]'hic) := by
          simp only [coefficientAtIndex, List.getD_eq_getElem _ _ hic]
        have hnext : (if zero then ok output else do
            let q ← num.Q.Insts.CoreCloneClone.clone (coefficients.val[index.val]'hic)
            let term ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice policy_residual.LogTerm)
              target.logarithms index
            let argument ← amount.ScalarExpr.Insts.CoreCloneClone.clone core.clone.CloneUsize term.argument
            alloc.vec.Vec.push output { coefficient := q, argument }) ⦃ next =>
            RemainingPrefix target coefficients K (index.val + 1) next ⦄ := by
          cases zero with
          | true =>
            simp only [↓reduceIte, spec_ok]
            refine ⟨by have := houtput.length; omega, houtput.coefficient_representation, houtput.arguments, ?_⟩
            intro env
            rw [houtput.value]
            simp [weightedPrefix, Finset.sum_range_succ, hindexValue, hzero.mp rfl]
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, q_clone_eq, ok_bind]
            rw [alloc.vec.Vec.index_slice_index,
              eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec target.logarithms index hi)]
            simp only [ok_bind, expression_clone_eq]
            refine spec_mono (alloc.vec.Vec.push_spec output
              { coefficient := coefficients.val[index.val]'hic,
                argument := (target.logarithms.val[index.val]'hi).argument }
              (by have := houtput.length; omega)) ?_
            intro next hpush
            refine ⟨by simp [hpush]; have := houtput.length; omega, ?_, ?_, ?_⟩
            · intro term hterm
              rw [hpush] at hterm
              rcases List.mem_append.mp hterm with hbefore | hlast
              · exact houtput.coefficient_representation term hbefore
              · simp only [List.mem_singleton] at hlast
                subst term
                exact hcoefficient
            · intro term hterm
              rw [hpush] at hterm
              rcases List.mem_append.mp hterm with hbefore | hlast
              · exact houtput.arguments term hbefore
              · simp only [List.mem_singleton] at hlast
                subst term
                exact ⟨target.logarithms.val[index.val]'hi, List.getElem_mem hi, rfl⟩
            · intro env
              rw [hpush, expanded_append, houtput.value]
              simp [weightedPrefix, Finset.sum_range_succ, hindexValue, originalLog, hi]
        apply WP.spec_bind hnext
        intro next hnext
        apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
        intro index1 hindex1
        have hv : index1.val = index.val + 1 := by simpa using hindex1
        rw [spec_ok]
        dsimp only
        exact ⟨⟨by omega, by simpa only [hv] using hnext⟩, by omega⟩
      · rw [ite_eq_right hlt, spec_ok]
        have hend : index.val = target.logarithms.val.length := by
          have : ¬index.val < target.logarithms.val.length := by simpa [alloc.vec.Vec.len] using hlt
          omega
        simpa only [hend] using houtput
    · refine ⟨by simp, ?_, ?_, ?_, ?_⟩
      · simp
      · simp
      · simp
      · intro env
        simp [expanded, weightedPrefix]
  apply WP.spec_bind hloop
  intro output houtput
  simpa only [spec_ok] using houtput

private theorem coefficient_index_mut_eq (values : alloc.vec.Vec num.Q) (index : Std.Usize)
    (hi : index.val < values.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice num.Q) values index =
      ok (values.val[index.val]'hi, values.set index) := by
  rw [alloc.vec.Vec.index_mut_slice_index]
  obtain ⟨⟨value, back⟩, hresult, hvalue, hback⟩ :=
    exists_ok_of_spec (alloc.vec.Vec.index_mut_usize_spec values index hi)
  rw [hresult, hvalue, hback]

structure ComparisonStepEstablished (target : policy_residual.PolicyResidual)
    (state : Slice Std.Usize) (premises : Slice policy_invariant.StateConstraint) (bounds : Slice Bound)
    (witness : policy_log_bound.LogComparisonWitness) (terms : Std.U64) (B K N : Nat)
    (before after : policy_log_bound.LogReduction) : Prop where
  length : after.coefficients.val.length = target.logarithms.val.length
  coefficients : CoefficientsWF after.coefficients.val (K + N + 1)
  scalar_wf : ScalarExprWF after.scalar
  scalar_form : formLimbCap after.scalar ≤ formLimbCap before.scalar + 1
  scalar_remainder : remainderCost B after.scalar ≤ remainderCost B before.scalar + comparisonScalarStep N terms
  indices : ComparisonIndices target witness
  capacity :
    0 < coefficientAtIndex before.coefficients.val witness.numerator.val ∧
    coefficientAtIndex before.coefficients.val witness.denominator.val < 0 ∧
    0 < absPosQ witness.coefficient ∧
    absPosQ witness.coefficient ≤ coefficientAtIndex before.coefficients.val witness.numerator.val ∧
    absPosQ witness.coefficient ≤ -coefficientAtIndex before.coefficients.val witness.denominator.val
  accounting : ∀ index, index < target.logarithms.val.length →
    coefficientAtIndex after.coefficients.val index =
      if index = witness.numerator.val then
        coefficientAtIndex before.coefficients.val index - absPosQ witness.coefficient
      else if index = witness.denominator.val then
        coefficientAtIndex before.coefficients.val index + absPosQ witness.coefficient
      else coefficientAtIndex before.coefficients.val index
  lower : ∀ env, SourceHolds state premises bounds env →
    (expressionValue after.scalar env : ℝ) + weightedCoefficients target.logarithms.val after.coefficients.val env ≤
      (expressionValue before.scalar env : ℝ) + weightedCoefficients target.logarithms.val before.coefficients.val env

def ComparisonStepResult (target : policy_residual.PolicyResidual)
    (state : Slice Std.Usize) (premises : Slice policy_invariant.StateConstraint) (bounds : Slice Bound)
    (witness : policy_log_bound.LogComparisonWitness) (terms : Std.U64) (B K N : Nat)
    (before : policy_log_bound.LogReduction) : certificate.Verdict policy_log_bound.LogReduction → Prop
  | .Established after => ComparisonStepEstablished target state premises bounds witness terms B K N before after
  | .Rejected _ | .Refuted _ _ _ => True

theorem apply_log_comparison_spec (state : Slice Std.Usize)
    (target : policy_residual.PolicyResidual) (premises : Slice policy_invariant.StateConstraint)
    (bounds : Slice Bound) (comparisons : Slice policy_log_bound.LogComparisonWitness)
    (logarithms : Slice policy_log_bound.LogBoundWitness) (terms : Std.U64)
    (witness : policy_log_bound.LogComparisonWitness) (B C L N F R K : Nat)
    (resources : ComparisonSourceResources state target premises bounds comparisons logarithms terms B C L N F R)
    (hw : witness ∈ comparisons.val) (before : policy_log_bound.LogReduction)
    (hshape : before.coefficients.val.length = target.logarithms.val.length)
    (hcoefficients : CoefficientsWF before.coefficients.val K) (hK : K ≤ L)
    (hscalar : ScalarExprWF before.scalar)
    (hcapacity : ComparisonProofCapacity state.val.length premises.val.length B C witness) :
    policy_log_bound.apply_log_comparison state target premises bounds witness terms before
      ⦃ result => ComparisonStepResult target state premises bounds witness terms B K N before result ⦄ := by
  unfold policy_log_bound.apply_log_comparison
  have hlength : alloc.vec.Vec.len before.coefficients = alloc.vec.Vec.len target.logarithms :=
    UScalar.eq_of_val_eq (by simpa [alloc.vec.Vec.len] using hshape)
  simp only [hlength, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  apply WP.spec_bind (comparison_indices_valid_spec target witness resources.logarithm_length)
  intro valid hvalid
  cases valid with
  | false => simp [ComparisonStepResult]
  | true =>
    simp only [↓reduceIte]
    have hindices := hvalid.mp rfl
    have hn := hindices.1
    have hd := hindices.2.1
    have hne : witness.numerator.val ≠ witness.denominator.val := by
      intro h
      exact hindices.2.2.1 (UScalar.eq_of_val_eq h)
    have hnc : witness.numerator.val < before.coefficients.val.length := by omega
    have hdc : witness.denominator.val < before.coefficients.val.length := by omega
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
    have hnwf := hcoefficients _ (List.getElem_mem hnc)
    have hdwf := hcoefficients _ (List.getElem_mem hdc)
    have hwr := (resources.comparison_witnesses witness hw).1
    apply WP.spec_bind (comparison_remainders_spec _ _ witness.coefficient K N hnwf.1 hdwf.1 hwr.1
      hnwf.2 hdwf.2 hwr.2.1 (by have := resources.reduction_arithmetic; omega))
    intro remainders hremainders
    cases remainders with
    | None => simp [ComparisonStepResult]
    | Some pair =>
      obtain ⟨left, right⟩ := pair
      obtain ⟨hlw, hls, hrw, hrs, hlv, hrv, hnpos, hdneg, hlpos, hrneg⟩ := hremainders
      apply WP.spec_bind (check_log_comparison_support_spec state target premises bounds comparisons
        logarithms terms witness B C L N F R resources hw hcapacity)
      intro support hsupport
      cases support with
      | Rejected reason => simp [ComparisonStepResult]
      | Refuted kind location violation => simp [ComparisonStepResult]
      | Established checked =>
        apply WP.spec_bind (log_comparison_constant_spec witness terms N hwr resources.ratio_logarithm
          resources.ratio_contribution)
        intro contribution hcontribution
        cases contribution with
        | None => simp [ComparisonStepResult]
        | Some contribution =>
          obtain ⟨hcw, hcs, hcv⟩ := hcontribution
          simp only [constant_expression_eq, add_expression_eq, ok_bind]
          rw [coefficient_index_mut_eq before.coefficients witness.numerator hnc]
          simp only [ok_bind]
          have hsecond : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice num.Q)
              (before.coefficients.set witness.numerator left) witness.denominator ⦃ pair =>
              pair.2 = (before.coefficients.set witness.numerator left).set witness.denominator ⦄ := by
            rw [coefficient_index_mut_eq (before.coefficients.set witness.numerator left) witness.denominator
              (by simpa using hdc), spec_ok]
          apply WP.spec_bind hsecond
          rintro ⟨previous, back⟩ hback
          change (ok (certificate.Verdict.Established
            ({ scalar := .Add before.scalar (.Const contribution), coefficients := back right } :
              policy_log_bound.LogReduction))) ⦃ result =>
                ComparisonStepResult target state premises bounds witness terms B K N before result ⦄
          rw [spec_ok]
          change ComparisonStepEstablished target state premises bounds witness terms B K N before
            { scalar := .Add before.scalar (.Const contribution), coefficients := back right }
          have hback' : back = (before.coefficients.set witness.numerator left).set witness.denominator := hback
          rw [hback']
          have hmass := absPosQ_pos witness.coefficient hwr.1
          have hleft : absQ left = coefficientAtIndex before.coefficients.val witness.numerator.val -
              absPosQ witness.coefficient := by simpa only [hnv] using hlv
          have hright : absQ right = coefficientAtIndex before.coefficients.val witness.denominator.val +
              absPosQ witness.coefficient := by simpa only [hdv] using hrv
          refine ⟨by simpa using hshape, ?_, ?_, ?_, ?_, hindices, ?_, ?_, ?_⟩
          · simp only [alloc.vec.Vec.set_val_eq]
            exact coefficients_set _ _ _ (K + N + 1)
              (coefficients_set _ _ _ (K + N + 1)
                (coefficients_mono _ K (K + N + 1) hcoefficients (by omega)) hlw hls) hrw hrs
          · exact (represents_add before.scalar (.Const contribution) _ _
              (expression_represents _ hscalar) (FeeExpression.represents_constant contribution hcw)).1
          · simp [formLimbCap]
          · simp only [remainderCost, expressionCost, comparisonScalarStep]
            omega
          · exact ⟨by simpa only [hnv] using hnpos, by simpa only [hdv] using hdneg,
              hmass, by linarith, by linarith⟩
          · intro index hi
            simp only [alloc.vec.Vec.set_val_eq]
            rw [coefficient_set _ witness.denominator.val right index (by simpa [hshape] using hi),
              coefficient_set _ witness.numerator.val left index (by omega)]
            by_cases hd' : index = witness.denominator.val
            · subst index
              simp [Ne.symm hne, hright]
            · by_cases hn' : index = witness.numerator.val
              · subst index
                simp [hd', hleft]
              · simp [hn', hd']
          · intro env henvironment
            have hsource := hsupport.2.2 env henvironment
            have hdenominator : (0 : ℝ) < (expressionValue (originalArgument target witness.denominator) env : ℝ) := by
              exact_mod_cast lt_of_lt_of_le hsupport.2.1 hsource.1
            have hratio : (0 : ℝ) < (absPosQ witness.ratio : ℝ) := by
              exact_mod_cast absPosQ_pos witness.ratio hwr.2.2.1
            have hcomparison : (absPosQ witness.ratio : ℝ) *
                (expressionValue (originalArgument target witness.denominator) env : ℝ) ≤
                (expressionValue (originalArgument target witness.numerator) env : ℝ) := by
              exact_mod_cast hsource.2
            have hbound := le_trans hcv (mul_le_mul_of_nonneg_left
              (log_ratio_lower _ _ _ hdenominator hratio hcomparison).2
              (show (0 : ℝ) ≤ (absPosQ witness.coefficient : ℝ) from by exact_mod_cast le_of_lt hmass))
            have haccount := double_set_accounting target.logarithms.val before.coefficients.val
              witness.numerator.val witness.denominator.val left right (absPosQ witness.coefficient) env
              hshape hn hd hne hleft hright
            simp only [originalArgument, List.getElem?_eq_getElem hn, List.getElem?_eq_getElem hd] at hbound
            simp only [originalLog, dite_eq_left hn, dite_eq_left hd] at haccount
            rw [represents_value _ _ (represents_add before.scalar (.Const contribution) _ _
              (expression_represents _ hscalar) (FeeExpression.represents_constant contribution hcw)) env,
              Rat.cast_add]
            simp only [alloc.vec.Vec.set_val_eq]
            rw [haccount]
            linarith

end SemArb.Realization.PolicyLogComparison
