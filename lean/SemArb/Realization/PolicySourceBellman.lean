import SemArb.Realization.PolicySubstitution
import SemArb.Realization.PolicyEvent
import SemArb.Realization.PolicyEventUpdate
import SemArb.Realization.FeeExpression
import SemArb.Realization.PolicyResidualAlgebra
import SemArb.World.PolicyMomentDual

/-! Bellman residuals retain the source bankroll functional and one simultaneous native
event. These construction theorems establish formula identity; the source invariant must
separately establish positive wealth before and after that same event. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace SemArb.Realization.PolicySourceBellman

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.PolicyOperator
open SemArb.Realization.PolicyInvariant SemArb.Realization.PolicySubstitution
open SemArb.Realization.PolicyEvent
open SemArb.Realization.PolicyEventUpdate
open SemArb.Realization.PolicyResidual
open scoped BigOperators

theorem vector_deref_values {T : Type} (values : alloc.vec.Vec T) :
    (alloc.vec.Vec.deref values).val = values.val := by
  simp [alloc.vec.Vec.deref]

theorem inputEnv_deref (inputs : alloc.vec.Vec Expression)
    (hslice : InputsWF (alloc.vec.Vec.deref inputs).val) (hvec : InputsWF inputs.val)
    (env : Std.Usize → ℚ) :
    inputEnv (alloc.vec.Vec.deref inputs).val hslice env = inputEnv inputs.val hvec env := by
  funext coordinate
  simp [inputEnv, alloc.vec.Vec.deref]

noncomputable def logarithmValue (term : policy_residual.LogTerm)
    (env : Std.Usize → ℚ) : ℝ :=
  (absQ term.coefficient : ℝ) * Real.log (expressionValue term.argument env : ℝ)

noncomputable def logarithmsValue (terms : List policy_residual.LogTerm)
    (env : Std.Usize → ℚ) : ℝ :=
  (terms.map (fun term => logarithmValue term env)).sum

noncomputable def value (residual : policy_residual.PolicyResidual)
    (env : Std.Usize → ℚ) : ℝ :=
  (expressionValue residual.scalar env : ℝ) + logarithmsValue residual.logarithms.val env

theorem sum_lookup_prefix {α : Type} (items : List α) (f : α → ℝ) (count : Nat)
    (hcount : count ≤ items.length) :
    (∑ i ∈ Finset.range count, (items[i]?.map f).getD 0) =
      ((items.take count).map f).sum := by
  induction count with
  | zero => simp
  | succ count ih =>
    have hi : count < items.length := by omega
    rw [Finset.sum_range_succ, ih (by omega), List.take_succ_eq_append_getElem hi]
    simp only [List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some,
      List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]

/-- The executable interval checker's grouping of identical logarithms still denotes
every original weighted logarithm, including pairs that cancel. -/
theorem residualValue_eq_value (residual : policy_residual.PolicyResidual)
    (hs : ScalarExprWF residual.scalar) (ha : LogArgumentsWF residual.logarithms.val)
    (env : Std.Usize → ℚ) : residualValue residual hs ha env = value residual env := by
  rw [residualValue_eq_expansion]
  have hsum :
      (∑ j ∈ Finset.range residual.logarithms.val.length,
        (rawCoefficient residual.logarithms.val j : ℝ) *
          rawLogValue residual.logarithms.val ha env j) =
      logarithmsValue residual.logarithms.val env := by
    calc
      _ = ∑ j ∈ Finset.range residual.logarithms.val.length,
          (residual.logarithms.val[j]?.map (fun term => logarithmValue term env)).getD 0 := by
        apply Finset.sum_congr rfl
        intro j hj
        have hi : j < residual.logarithms.val.length := Finset.mem_range.mp hj
        simp only [rawCoefficient, rawLogValue, List.getElem?_eq_getElem hi,
          dite_eq_left hi, Option.map_some, Option.getD_some, logarithmValue,
          expressionValue, dite_eq_left (ha _ (List.getElem_mem hi))]
      _ = _ := by
        simpa only [List.take_length, logarithmsValue] using
          sum_lookup_prefix residual.logarithms.val (fun term => logarithmValue term env)
            residual.logarithms.val.length (by rfl)
  rw [hsum]
  simp only [value, expressionValue, dite_eq_left hs]

theorem logarithmsValue_append (left right : List policy_residual.LogTerm)
    (env : Std.Usize → ℚ) :
    logarithmsValue (left ++ right) env = logarithmsValue left env + logarithmsValue right env := by
  simp [logarithmsValue]

theorem logarithmValue_represents (term : policy_residual.LogTerm)
    (meaning : (Std.Usize → ℚ) → ℚ) (h : Represents term.argument meaning)
    (env : Std.Usize → ℚ) :
    logarithmValue term env = (absQ term.coefficient : ℝ) * Real.log (meaning env : ℝ) := by
  rw [logarithmValue, represents_value term.argument meaning h env]

theorem logarithmsValue_pair (terms : List policy_residual.LogTerm)
    (coefficient negative : num.Q) (hnegative : absQ negative = -absQ coefficient)
    (next current : Expression) (env : Std.Usize → ℚ) :
    logarithmsValue (terms ++ [⟨coefficient, next⟩, ⟨negative, current⟩]) env =
      logarithmsValue terms env + (absQ coefficient : ℝ) *
        (Real.log (expressionValue next env : ℝ) - Real.log (expressionValue current env : ℝ)) := by
  rw [logarithmsValue_append]
  simp only [logarithmsValue, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    logarithmValue, hnegative, Rat.cast_neg]
  ring

noncomputable def biasLogDelta (terms : List policy_residual.LogTerm)
    (count : Nat) (current next : Std.Usize → ℚ) : ℝ :=
  logarithmsValue (terms.take count) next - logarithmsValue (terms.take count) current

theorem biasLogDelta_succ (terms : List policy_residual.LogTerm) (count : Nat)
    (hi : count < terms.length) (current next : Std.Usize → ℚ) :
    biasLogDelta terms (count + 1) current next = biasLogDelta terms count current next +
      (absQ (terms[count]'hi).coefficient : ℝ) *
        (Real.log (expressionValue (terms[count]'hi).argument next : ℝ) -
          Real.log (expressionValue (terms[count]'hi).argument current : ℝ)) := by
  simp only [biasLogDelta, List.take_succ_eq_append_getElem hi,
    logarithmsValue, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    logarithmValue, add_zero]
  ring

def LogTermWF (term : policy_residual.LogTerm) : Prop :=
  QWF term.coefficient ∧ ScalarExprWF term.argument

def ResidualWF (residual : policy_residual.PolicyResidual) : Prop :=
  ScalarExprWF residual.scalar ∧ ∀ term ∈ residual.logarithms.val, LogTermWF term

def LogTermsResources (terms : List policy_residual.LogTerm) (B C : Nat) : Prop :=
  ∀ term ∈ terms, LogTermWF term ∧ qLimbs term.coefficient ≤ C ∧
    expressionCost B term.argument ≤ C

theorem residual_wf_arguments (residual : policy_residual.PolicyResidual)
    (h : ResidualWF residual) : LogArgumentsWF residual.logarithms.val :=
  fun term ht => (h.2 term ht).2

def ObservableBias (state : List Std.Usize) (bias : policy_residual.PolicyResidual) : Prop :=
  StateExpression state bias.scalar ∧
    ∀ term ∈ bias.logarithms.val, StateExpression state term.argument

def logTermAt (terms : List policy_residual.LogTerm) (index : Nat) : policy_residual.LogTerm :=
  terms.getD index ⟨.Zero, .Const .Zero⟩

def BiasPrefix (state : List Std.Usize) (terms : List policy_residual.LogTerm) (count : Nat) : Prop :=
  ∀ j, j < count → StateExpression state (logTermAt terms j).argument

theorem biasPrefix_succ (state : List Std.Usize) (terms : List policy_residual.LogTerm)
    (count : Nat) : BiasPrefix state terms (count + 1) ↔
      BiasPrefix state terms count ∧ StateExpression state (logTermAt terms count).argument := by
  constructor
  · intro h
    exact ⟨fun j hj => h j (by omega), h count (by omega)⟩
  · rintro ⟨hbefore, hlast⟩ j hj
    by_cases heq : j = count
    · subst j; exact hlast
    · exact hbefore j (by omega)

theorem biasPrefix_all (state : List Std.Usize) (terms : List policy_residual.LogTerm) :
    BiasPrefix state terms terms.length ↔ ∀ term ∈ terms, StateExpression state term.argument := by
  constructor
  · intro h term hterm
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hterm
    simpa only [logTermAt, List.getD_eq_getElem _ _ hj] using h j hj
  · intro h j hj
    simpa only [logTermAt, List.getD_eq_getElem _ _ hj] using h _ (List.getElem_mem hj)

theorem observable_bias_loop_spec (terms : alloc.vec.Vec policy_residual.LogTerm)
    (state : Slice Std.Usize) (initial : Bool)
    (htlen : terms.val.length < Usize.max) (hslen : state.val.length < Usize.max) :
    policy_bellman.observable_bias_loop terms state initial 0#usize ⦃ valid =>
      valid = true ↔ initial = true ∧ BiasPrefix state.val terms.val terms.val.length ⦄ := by
  unfold policy_bellman.observable_bias_loop
  apply loop.spec_decr_nat
    (measure := fun s : Bool × Std.Usize => terms.val.length - s.2.val)
    (inv := fun s : Bool × Std.Usize => s.2.val ≤ terms.val.length ∧
      (s.1 = true ↔ initial = true ∧ BiasPrefix state.val terms.val s.2.val))
  · rintro ⟨valid, i⟩ ⟨hile, hvalid⟩
    unfold policy_bellman.observable_bias_loop.body
    dsimp only at *
    by_cases hlt : i < alloc.vec.Vec.len terms
    · rw [ite_eq_left hlt]
      have hi : i.val < terms.val.length := by simpa [alloc.vec.Vec.len] using hlt
      cases valid with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
        constructor
        · intro h; contradiction
        · rintro ⟨hfirst, hall⟩
          have hprefix : BiasPrefix state.val terms.val i.val := fun j hj => hall j (by omega)
          exact Bool.noConfusion (hvalid.mpr ⟨hfirst, hprefix⟩)
      | true =>
        simp only [↓reduceIte, alloc.vec.Vec.index_slice_index]
        rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec terms i hi)]
        simp only [ok_bind]
        apply WP.spec_bind (state_expression_spec (terms.val[i.val]'hi).argument state hslen)
        intro nextValid hnextValid
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        intro next hnext
        have hn : next.val = i.val + 1 := by simpa using hnext
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [hn, biasPrefix_succ]
        have hbefore := hvalid.mp rfl
        simpa only [logTermAt, List.getD_eq_getElem _ _ hi, hbefore.1,
          hbefore.2, true_and] using hnextValid
    · rw [ite_eq_right hlt, spec_ok]
      have hend : i.val = terms.val.length := by
        have : ¬i.val < terms.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      simpa only [hend] using hvalid
  · simp [BiasPrefix]

/-- The actual guard checks every scalar and logarithm argument for observable inputs. -/
theorem observable_bias_spec (bias : policy_residual.PolicyResidual) (state : Slice Std.Usize)
    (htlen : bias.logarithms.val.length < Usize.max) (hslen : state.val.length < Usize.max) :
    policy_bellman.observable_bias bias state ⦃ valid => valid = true ↔ ObservableBias state.val bias ⦄ := by
  unfold policy_bellman.observable_bias
  apply WP.spec_bind (state_expression_spec bias.scalar state hslen)
  intro initial hinitial
  refine spec_mono (observable_bias_loop_spec bias.logarithms state initial htlen hslen) ?_
  intro valid hvalid
  simpa only [ObservableBias, hinitial, biasPrefix_all] using hvalid

theorem state_expression_value (expression : Expression) (state : List Std.Usize)
    (hwf : ScalarExprWF expression) (hs : StateExpression state expression)
    (left right : Std.Usize → ℚ) (hagree : ∀ i ∈ state, left i = right i) :
    expressionValue expression left = expressionValue expression right := by
  simp only [expressionValue, dite_eq_left hwf]
  exact state_expression_nonanticipating expression state hwf hs left right hagree

/-- A bias cannot inspect a future fill, price or release merely because the caller put it
inside a logarithm, including a logarithm whose coefficient happens to be zero. -/
theorem observable_bias_nonanticipating (state : List Std.Usize)
    (bias : policy_residual.PolicyResidual) (hwf : ResidualWF bias)
    (hs : ObservableBias state bias) (left right : Std.Usize → ℚ)
    (hagree : ∀ i ∈ state, left i = right i) : value bias left = value bias right := by
  unfold value logarithmsValue
  rw [state_expression_value bias.scalar state hwf.1 hs.1 left right hagree]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro term hterm
  unfold logarithmValue
  rw [state_expression_value term.argument state (hwf.2 term hterm).2
    (hs.2 term hterm) left right hagree]

def featureAt (features : Slice Expression) (index : Nat) : Expression :=
  features.val.getD index (.Const .Zero)

def MomentPrefix (dimension : Std.Usize) (features : Slice Expression)
    (multipliers : Slice num.Q) (count : Nat) : Prop :=
  ∀ j, j < count → 0 ≤ weightAt multipliers j ∧
    ExpressionInDimension dimension (featureAt features j)

noncomputable def momentValue (features : Slice Expression) (multipliers : Slice num.Q)
    (count : Nat) (env : Std.Usize → ℚ) : ℚ :=
  ∑ j ∈ Finset.range count, weightAt multipliers j * expressionValue (featureAt features j) env

def momentCost (B : Nat) (features : Slice Expression) (multipliers : Slice num.Q)
    (count : Nat) : Nat :=
  ∑ j ∈ Finset.range count,
    (qLimbs (multipliers.val.getD j .Zero) + expressionCost B (featureAt features j) + 4)

theorem momentValue_succ (features : Slice Expression) (multipliers : Slice num.Q)
    (count : Nat) (env : Std.Usize → ℚ) :
    momentValue features multipliers (count + 1) env = momentValue features multipliers count env +
      weightAt multipliers count * expressionValue (featureAt features count) env := by
  simp only [momentValue, Finset.sum_range_succ]

theorem momentCost_succ (B : Nat) (features : Slice Expression) (multipliers : Slice num.Q)
    (count : Nat) :
    momentCost B features multipliers (count + 1) = momentCost B features multipliers count +
      (qLimbs (multipliers.val.getD count .Zero) + expressionCost B (featureAt features count) + 4) := by
  simp only [momentCost, Finset.sum_range_succ]

theorem momentPrefix_succ (dimension : Std.Usize) (features : Slice Expression)
    (multipliers : Slice num.Q) (count : Nat) :
    MomentPrefix dimension features multipliers (count + 1) ↔
      MomentPrefix dimension features multipliers count ∧ 0 ≤ weightAt multipliers count ∧
      ExpressionInDimension dimension (featureAt features count) := by
  constructor
  · intro h
    exact ⟨fun j hj => h j (by omega), h count (by omega)⟩
  · rintro ⟨hbefore, hlast⟩ j hj
    by_cases heq : j = count
    · subst j; exact hlast
    · exact hbefore j (by omega)

def MomentsResult (dimension : Std.Usize) (scalar : Expression) (features : Slice Expression)
    (multipliers : Slice num.Q) (B : Nat) : opt.Opt Expression → Prop
  | .None => True
  | .Some output =>
      features.val.length = multipliers.val.length ∧
      MomentPrefix dimension features multipliers features.val.length ∧
      Represents output (fun env => expressionValue scalar env -
        momentValue features multipliers features.val.length env) ∧
      expressionCost B output ≤ expressionCost B scalar +
        momentCost B features multipliers features.val.length

theorem subtract_moments_loop_spec (dimension : Std.Usize) (scalar : Expression)
    (features : Slice Expression) (multipliers : Slice num.Q) (B : Nat)
    (hs : ScalarExprWF scalar) (hf : InputsWF features.val)
    (hm : ∀ q ∈ multipliers.val, QWF q)
    (hlen : features.val.length = multipliers.val.length)
    (hindex : features.val.length < Usize.max) :
    policy_bellman.subtract_moments_loop dimension features multipliers scalar 0#usize true
      ⦃ result => result.2 = true →
        MomentPrefix dimension features multipliers features.val.length ∧
        Represents result.1 (fun env => expressionValue scalar env -
          momentValue features multipliers features.val.length env) ∧
        expressionCost B result.1 ≤ expressionCost B scalar +
          momentCost B features multipliers features.val.length ⦄ := by
  unfold policy_bellman.subtract_moments_loop
  apply loop.spec_decr_nat
    (measure := fun s : Expression × Std.Usize × Bool => features.val.length - s.2.1.val)
    (inv := fun s : Expression × Std.Usize × Bool => s.2.1.val ≤ features.val.length ∧
      (s.2.2 = true → MomentPrefix dimension features multipliers s.2.1.val ∧
        Represents s.1 (fun env => expressionValue scalar env - momentValue features multipliers s.2.1.val env) ∧
        expressionCost B s.1 ≤ expressionCost B scalar + momentCost B features multipliers s.2.1.val))
  · rintro ⟨out, i, valid⟩ ⟨hile, hvalid⟩
    unfold policy_bellman.subtract_moments_loop.body
    dsimp only at *
    by_cases hlt : i < Slice.len features
    · rw [ite_eq_left hlt]
      have hi : i.val < features.val.length := by simpa [Slice.len] using hlt
      have him : i.val < multipliers.val.length := by omega
      cases valid with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        rw [eq_ok_of_spec_eq (Slice.index_usize_spec multipliers i him)]
        simp only [ok_bind]
        have hqwf := hm _ (List.getElem_mem him)
        apply WP.spec_bind (q_is_negative_spec (multipliers.val[i.val]'him) hqwf)
        intro negative hnegative
        cases negative with
        | true =>
          simp only [↓reduceIte, ok_bind]
          apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
          intro next hnext
          have hn : next.val = i.val + 1 := by simpa using hnext
          rw [spec_ok]
          dsimp only
          exact ⟨⟨by omega, by simp⟩, by omega⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [eq_ok_of_spec_eq (Slice.index_usize_spec features i hi)]
          simp only [ok_bind]
          obtain ⟨inDimension, hinResult, hinDimension⟩ := exists_ok_of_spec
            (expression_in_dimension_spec (features.val[i.val]'hi) dimension)
          rw [hinResult]
          simp only [ok_bind]
          cases inDimension with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, ok_bind]
            apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
            intro next hnext
            have hn : next.val = i.val + 1 := by simpa using hnext
            rw [spec_ok]
            dsimp only
            exact ⟨⟨by omega, by simp⟩, by omega⟩
          | true =>
            simp only [↓reduceIte, constant_expression_eq, FeeExpression.multiply_expression_eq,
              subtract_expression_eq, ok_bind]
            apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
            intro next hnext
            have hn : next.val = i.val + 1 := by simpa using hnext
            rw [spec_ok]
            dsimp only
            refine ⟨⟨by omega, ?_⟩, by omega⟩
            intro _
            obtain ⟨hprefix, hout, hcost⟩ := hvalid rfl
            have hnonnegative : 0 ≤ absQ (multipliers.val[i.val]'him) := by
              apply le_of_not_gt
              intro hltzero
              exact Bool.noConfusion (hnegative.mpr hltzero)
            refine ⟨?_, ?_, ?_⟩
            · rw [hn, momentPrefix_succ]
              refine ⟨hprefix, ?_, ?_⟩
              · simpa only [weightAt, List.getD_eq_getElem _ _ him] using hnonnegative
              · simpa only [featureAt, List.getD_eq_getElem _ _ hi] using hinDimension.mp rfl
            · have hterm := FeeExpression.represents_multiply
                (.Const (multipliers.val[i.val]'him)) (features.val[i.val]'hi)
                (fun _ => absQ (multipliers.val[i.val]'him)) (expressionValue (features.val[i.val]'hi))
                (FeeExpression.represents_constant _ hqwf)
                (expression_represents _ (hf _ (List.getElem_mem hi)))
              refine represents_congr _ _ _ (represents_subtract _ _ _ _ hout hterm) ?_
              intro env
              rw [hn, momentValue_succ]
              simp only [weightAt, featureAt, List.getD_eq_getElem _ _ him,
                List.getD_eq_getElem _ _ hi]
              ring
            · rw [hn, momentCost_succ]
              simp only [expressionCost, featureAt, List.getD_eq_getElem _ _ him,
                List.getD_eq_getElem _ _ hi]
              omega
    · rw [ite_eq_right hlt, spec_ok]
      have hend : i.val = features.val.length := by
        have : ¬i.val < features.val.length := by simpa [Slice.len] using hlt
        omega
      simpa only [hend] using hvalid
  · refine ⟨by simp, ?_⟩
    intro _
    refine ⟨by simp [MomentPrefix], ?_, by simp [momentCost]⟩
    exact represents_congr _ _ _ (expression_represents scalar hs) (by intro env; simp [momentValue])

/-- The executable constructor subtracts all source features with nonnegative multipliers;
malformed dimensions, negative weights and undeclared inputs cannot produce a residual. -/
theorem subtract_moments_spec (dimension : Std.Usize) (scalar : Expression)
    (features : Slice Expression) (multipliers : Slice num.Q) (B : Nat)
    (hs : ScalarExprWF scalar) (hf : InputsWF features.val)
    (hm : ∀ q ∈ multipliers.val, QWF q) (hindex : features.val.length < Usize.max) :
    policy_bellman.subtract_moments dimension scalar features multipliers ⦃ result =>
      MomentsResult dimension scalar features multipliers B result ⦄ := by
  unfold policy_bellman.subtract_moments
  by_cases hbad : Slice.len features != Slice.len multipliers
  · simp [hbad, MomentsResult]
  · rw [ite_eq_right hbad]
    have hlen : features.val.length = multipliers.val.length := by simpa [Slice.len] using hbad
    apply WP.spec_bind (subtract_moments_loop_spec dimension scalar features multipliers B hs hf hm hlen hindex)
    rintro ⟨out, valid⟩ hresult
    cases valid with
    | false => simp [MomentsResult]
    | true =>
      change (ok (.Some out) : Result (opt.Opt Expression)) ⦃ result =>
        MomentsResult dimension scalar features multipliers B result ⦄
      rw [spec_ok]
      exact ⟨hlen, hresult rfl⟩

def bellmanSign : policy_bellman.BellmanDirection → ℚ
  | .Lower => 1
  | .Upper => -1

theorem append_logarithm_spec (terms : alloc.vec.Vec policy_residual.LogTerm)
    (coefficient : num.Q) (argument : Expression) (hspace : terms.val.length < Usize.max) :
    policy_bellman.append_logarithm terms coefficient argument ⦃ output =>
      output.val = terms.val ++ [⟨coefficient, argument⟩] ⦄ := by
  exact alloc.vec.Vec.push_spec terms ⟨coefficient, argument⟩ hspace

theorem directional_scalar_spec (direction : policy_bellman.BellmanDirection)
    (difference time : Expression) (hd : ScalarExprWF difference) (ht : ScalarExprWF time)
    (B : Nat) :
    policy_bellman.directional_scalar direction difference time ⦃ output =>
      Represents output (fun env => expressionValue difference env -
        bellmanSign direction * expressionValue time env) ∧
      expressionCost B output ≤ expressionCost B difference + expressionCost B time + 2 ⦄ := by
  cases direction with
  | Lower =>
    simp only [policy_bellman.directional_scalar, subtract_expression_eq, spec_ok]
    refine ⟨?_, by simp only [expressionCost]; omega⟩
    simpa only [bellmanSign, one_mul] using
      represents_subtract difference time (expressionValue difference) (expressionValue time)
        (expression_represents difference hd) (expression_represents time ht)
  | Upper =>
    simp only [policy_bellman.directional_scalar, add_expression_eq, spec_ok]
    refine ⟨?_, by simp only [expressionCost]; omega⟩
    simpa only [bellmanSign, neg_one_mul, sub_neg_eq_add] using
      represents_add difference time (expressionValue difference) (expressionValue time)
        (expression_represents difference hd) (expression_represents time ht)

theorem logTermsResources_pair (terms : List policy_residual.LogTerm)
    (coefficient negative : num.Q) (next current : Expression) (B C : Nat)
    (hterms : LogTermsResources terms B C)
    (hc : QWF coefficient) (hn : QWF negative) (hcl : qLimbs coefficient ≤ C)
    (hnl : qLimbs negative ≤ C) (hnext : ScalarExprWF next) (hcurrent : ScalarExprWF current)
    (hnextc : expressionCost B next ≤ C) (hcurrentc : expressionCost B current ≤ C) :
    LogTermsResources (terms ++ [⟨coefficient, next⟩, ⟨negative, current⟩]) B C := by
  intro term hterm
  rcases List.mem_append.mp hterm with hbefore | hlast
  · exact hterms term hbefore
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlast
    rcases hlast with rfl | rfl
    · exact ⟨⟨hc, hnext⟩, hcl, hnextc⟩
    · exact ⟨⟨hn, hcurrent⟩, hnl, hcurrentc⟩

def WealthLogarithmsResult (direction : policy_bellman.BellmanDirection)
    (wealth successor : Expression) (B C : Nat)
    (output : alloc.vec.Vec policy_residual.LogTerm) : Prop :=
  output.val.length = 2 ∧ LogTermsResources output.val B C ∧
    ∀ env, logarithmsValue output.val env = (bellmanSign direction : ℝ) *
      (Real.log (expressionValue successor env : ℝ) - Real.log (expressionValue wealth env : ℝ))

/-- Both directions retain the original and successor wealth logarithms. Their argument
positivity remains a separate invariant obligation even when their coefficients cancel. -/
theorem append_wealth_logarithms_spec (direction : policy_bellman.BellmanDirection)
    (wealth successor : Expression) (B C : Nat) (hC : 1 ≤ C)
    (hw : ScalarExprWF wealth) (hs : ScalarExprWF successor)
    (hwc : expressionCost B wealth ≤ C) (hsc : expressionCost B successor ≤ C) :
    policy_bellman.append_wealth_logarithms direction wealth successor ⦃ output =>
      WealthLogarithmsResult direction wealth successor B C output ⦄ := by
  have hmax : 1 < Usize.max := by
    have := usize_max_ge_u32_max
    simp [U32.max, U32.numBits] at this
    omega
  unfold policy_bellman.append_wealth_logarithms
  have hcoefficient :
      (match direction with
      | .Lower => num.Q.one
      | .Upper => do let one ← num.Q.one; num.Q.neg one) ⦃ q =>
        absQ q = bellmanSign direction ∧ QWF q ∧ qLimbs q = 1 ⦄ := by
    cases direction with
    | Lower => exact q_one_spec
    | Upper =>
      apply WP.spec_bind q_one_spec
      intro one ⟨hov, how, hol⟩
      refine spec_mono (q_neg_spec one how) ?_
      rintro negative ⟨hnv, hnw, hnl⟩
      exact ⟨by simp [hnv, hov, bellmanSign], hnw, hnl.trans hol⟩
  apply WP.spec_bind hcoefficient
  intro coefficient ⟨hcv, hcw, hcl⟩
  rw [q_clone_eq]
  simp only [ok_bind]
  apply WP.spec_bind (append_logarithm_spec (alloc.vec.Vec.new policy_residual.LogTerm)
    coefficient successor (by simp; omega))
  intro first hfirst
  apply WP.spec_bind (q_neg_spec coefficient hcw)
  intro negative ⟨hnv, hnw, hnl⟩
  refine spec_mono (append_logarithm_spec first negative wealth (by simpa [hfirst] using hmax)) ?_
  intro output houtput
  have hout : output.val = [⟨coefficient, successor⟩, ⟨negative, wealth⟩] := by
    simpa [hfirst] using houtput
  refine ⟨by simp [hout], ?_, ?_⟩
  · rw [hout]
    exact logTermsResources_pair [] coefficient negative successor wealth B C
      (by simp [LogTermsResources]) hcw hnw (by omega) (by omega) hs hw hsc hwc
  · intro env
    rw [hout]
    simpa only [List.nil_append, logarithmsValue, List.map_nil, List.sum_nil,
      zero_add, hcv] using
      logarithmsValue_pair [] coefficient negative hnv successor wealth env

def BiasLogsPrefix (bias : policy_residual.PolicyResidual) (substitution : Slice Expression)
    (hin : InputsWF substitution.val) (initial : alloc.vec.Vec policy_residual.LogTerm)
    (B D count : Nat) (output : alloc.vec.Vec policy_residual.LogTerm) : Prop :=
  output.val.length = initial.val.length + 2 * count ∧
    LogTermsResources output.val B D ∧
    ∀ env, logarithmsValue output.val env = logarithmsValue initial.val env +
      biasLogDelta bias.logarithms.val count env (inputEnv substitution.val hin env)

theorem append_bias_logarithms_loop_spec (bias : policy_residual.PolicyResidual)
    (substitution : Slice Expression) (initial : alloc.vec.Vec policy_residual.LogTerm)
    (B C D : Nat) (hBC : B ≤ C) (hin : InputsWF substitution.val)
    (hinputs : ∀ input ∈ substitution.val, expressionCost B input ≤ C + 1)
    (hterms : LogTermsResources bias.logarithms.val C D)
    (hinitial : LogTermsResources initial.val B D)
    (hindex : bias.logarithms.val.length < Usize.max)
    (hspace : initial.val.length + 2 * bias.logarithms.val.length < Usize.max) :
    policy_bellman.append_bias_logarithms_loop bias substitution initial 0#usize true
      ⦃ result => result.2 = true →
        BiasLogsPrefix bias substitution hin initial B D bias.logarithms.val.length result.1 ⦄ := by
  unfold policy_bellman.append_bias_logarithms_loop
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec policy_residual.LogTerm × Std.Usize × Bool =>
      bias.logarithms.val.length - s.2.1.val)
    (inv := fun s : alloc.vec.Vec policy_residual.LogTerm × Std.Usize × Bool =>
      s.2.1.val ≤ bias.logarithms.val.length ∧
        (s.2.2 = true → BiasLogsPrefix bias substitution hin initial B D s.2.1.val s.1))
  · rintro ⟨current, i, valid⟩ ⟨hile, hvalid⟩
    unfold policy_bellman.append_bias_logarithms_loop.body
    dsimp only at *
    by_cases hlt : i < alloc.vec.Vec.len bias.logarithms
    · rw [ite_eq_left hlt]
      have hi : i.val < bias.logarithms.val.length := by simpa [alloc.vec.Vec.len] using hlt
      cases valid with
      | false => simp
      | true =>
        simp only [↓reduceIte, alloc.vec.Vec.index_slice_index]
        rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec bias.logarithms i hi)]
        simp only [ok_bind]
        have hterm := hterms _ (List.getElem_mem hi)
        obtain ⟨substituted, hrun, hsub⟩ := exists_ok_of_spec
          (PolicySubstitution.substitute_expression_spec
            (bias.logarithms.val[i.val]'hi).argument substitution hterm.1.2 hin B C hinputs)
        rw [hrun]
        simp only [ok_bind]
        cases substituted with
        | None =>
          simp only [ok_bind]
          apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
          intro next hnext
          have hn : next.val = i.val + 1 := by simpa using hnext
          rw [spec_ok]
          dsimp only
          exact ⟨⟨by omega, by simp⟩, by omega⟩
        | Some output =>
          have hcurrent := hvalid rfl
          have hlength := hcurrent.1
          simp only [q_clone_eq, ok_bind, Aeneas.Std.bind_assoc]
          apply WP.spec_bind (append_logarithm_spec current
            (bias.logarithms.val[i.val]'hi).coefficient output (by omega))
          intro first hfirst
          apply WP.spec_bind (q_neg_spec (bias.logarithms.val[i.val]'hi).coefficient hterm.1.1)
          intro negative ⟨hnv, hnw, hnl⟩
          rw [expression_clone_eq]
          simp only [ok_bind]
          have hfirstLength : first.val.length = current.val.length + 1 := by simp [hfirst]
          apply WP.spec_bind (append_logarithm_spec first negative
            (bias.logarithms.val[i.val]'hi).argument (by omega))
          intro appended happended
          apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
          intro next hnext
          have hn : next.val = i.val + 1 := by simpa using hnext
          have hout : appended.val = current.val ++
              [⟨(bias.logarithms.val[i.val]'hi).coefficient, output⟩,
               ⟨negative, (bias.logarithms.val[i.val]'hi).argument⟩] := by
            simp [happended, hfirst, List.append_assoc]
          rw [spec_ok]
          dsimp only
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          intro _
          refine ⟨?_, ?_, ?_⟩
          · simp [hout, hn, hlength]
            omega
          · rw [hout]
            exact logTermsResources_pair current.val
              (bias.logarithms.val[i.val]'hi).coefficient negative output
              (bias.logarithms.val[i.val]'hi).argument B D hcurrent.2.1
              hterm.1.1 hnw hterm.2.1 (by omega) hsub.1.1 hterm.1.2
              (le_trans hsub.2 hterm.2.2)
              (le_trans (expressionCost_mono _ B C hBC) hterm.2.2)
          · intro env
            rw [hout, logarithmsValue_pair _ _ _ hnv, hcurrent.2.2 env, hn,
              biasLogDelta_succ _ _ hi]
            rw [represents_value output _ hsub.1 env]
            ring
    · rw [ite_eq_right hlt, spec_ok]
      have hend : i.val = bias.logarithms.val.length := by
        have : ¬i.val < bias.logarithms.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      simpa only [hend] using hvalid
  · refine ⟨by simp, ?_⟩
    intro _
    exact ⟨by simp, hinitial, by intro env; simp [biasLogDelta, logarithmsValue]⟩

/-- Every original bias logarithm is evaluated at the same successor and subtracted at the
original state. The constructor cannot silently discard an argument that fails substitution. -/
theorem append_bias_logarithms_spec (bias : policy_residual.PolicyResidual)
    (substitution : Slice Expression) (initial : alloc.vec.Vec policy_residual.LogTerm)
    (B C D : Nat) (hBC : B ≤ C) (hin : InputsWF substitution.val)
    (hinputs : ∀ input ∈ substitution.val, expressionCost B input ≤ C + 1)
    (hterms : LogTermsResources bias.logarithms.val C D)
    (hinitial : LogTermsResources initial.val B D)
    (hindex : bias.logarithms.val.length < Usize.max)
    (hspace : initial.val.length + 2 * bias.logarithms.val.length < Usize.max) :
    policy_bellman.append_bias_logarithms bias substitution initial ⦃ result =>
      match result with
      | .None => True
      | .Some output =>
          BiasLogsPrefix bias substitution hin initial B D bias.logarithms.val.length output ⦄ := by
  unfold policy_bellman.append_bias_logarithms
  apply WP.spec_bind (append_bias_logarithms_loop_spec bias substitution initial B C D hBC
    hin hinputs hterms hinitial hindex hspace)
  rintro ⟨output, valid⟩ hresult
  cases valid with
  | false => simp
  | true =>
    change (ok (.Some output) : Result (opt.Opt (alloc.vec.Vec policy_residual.LogTerm))) ⦃ result =>
      match result with
      | .None => True
      | .Some out => BiasLogsPrefix bias substitution hin initial B D bias.logarithms.val.length out ⦄
    rw [spec_ok]
    exact hresult rfl

theorem statePrefix_bounded (dimension : Std.Usize) (state : Slice Std.Usize)
    (hstate : StatePrefix dimension state state.val.length) :
    ∀ coordinate ∈ state.val, coordinate < dimension := by
  intro coordinate hcoordinate
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hcoordinate
  simpa only [List.getD_eq_getElem _ _ hj] using (hstate j hj).1

theorem constraintValue_state_agree (state : List Std.Usize)
    (constraint : policy_invariant.StateConstraint) (hwf : ScalarExprWF constraint.remainder)
    (hs : StateExpression state constraint.remainder) (left right : Std.Usize → ℚ)
    (hagree : ∀ coordinate ∈ state, left coordinate = right coordinate) :
    constraintValue state constraint left = constraintValue state constraint right := by
  unfold constraintValue
  rw [state_expression_value constraint.remainder state hwf hs left right hagree]
  congr 1
  unfold linearPrefix
  apply Finset.sum_congr rfl
  intro j hj
  have hi : j < state.length := Finset.mem_range.mp hj
  rw [List.getD_eq_getElem _ _ hi, hagree _ (List.getElem_mem hi)]

def EventSubstitutionResult (dimension : Std.Usize) (updated : List Std.Usize)
    (transition : policy_operator.SymbolicTransition) (hwf : TransitionWF transition) :
    opt.Opt (alloc.vec.Vec Expression) → Prop
  | .None => True
  | .Some substitution =>
      SubstitutionsThrough dimension updated transition hwf updated.length substitution

theorem event_substitution_spec (program : policy_invariant.InvariantProgram)
    (index : Std.Usize) (hi : index.val < program.events.val.length)
    (hwf : TransitionWF (program.events.val[index.val]'hi).transition)
    (hdim : program.dimension.val < Usize.max)
    (hulen : (program.events.val[index.val]'hi).updated.val.length < Usize.max)
    (hpaths : ∀ path ∈ (program.events.val[index.val]'hi).transition.coordinates.val,
      path.postings.val.length < Usize.max) :
    policy_bellman.event_substitution program index ⦃ result =>
      EventSubstitutionResult program.dimension (program.events.val[index.val]'hi).updated.val
        (program.events.val[index.val]'hi).transition hwf result ⦄ := by
  unfold policy_bellman.event_substitution
  have hindex : ¬ index >= alloc.vec.Vec.len program.events := by
    simpa [alloc.vec.Vec.len] using Nat.not_le_of_gt hi
  rw [ite_eq_right hindex, alloc.vec.Vec.index_slice_index,
    eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec program.events index hi)]
  simp only [ok_bind]
  apply WP.spec_bind (event_update_spec program.dimension
    (alloc.vec.Vec.deref (program.events.val[index.val]'hi).updated)
    (program.events.val[index.val]'hi).transition hwf hdim
    (by simpa [alloc.vec.Vec.deref] using hulen) hpaths)
  intro result hresult
  cases result with
  | None => simp [EventSubstitutionResult]
  | Some output =>
    simp only [spec_ok, EventSubstitutionResult]
    simpa only [vector_deref_values] using hresult.2.2.1

def wealthExpressionCost (state : List Std.Usize) (wealth : policy_invariant.StateConstraint)
    (C : Nat) : Nat := residualCost state.length 0 C (expressionCost C wealth.remainder)

theorem wealth_expression_spec (state : Slice Std.Usize) (wealth : policy_invariant.StateConstraint)
    (C : Nat) (hwf : ConstraintResources wealth C) (hslen : state.val.length < Usize.max)
    (hcap : 6 * C + 4 < Usize.max) :
    policy_invariant.implication_residual state wealth
      (Std.Array.empty policy_invariant.StateConstraint).to_slice (Std.Array.empty num.Q).to_slice
      ⦃ result => match result with
      | .None => True
      | .Some expression => wealth.coefficients.val.length = state.val.length ∧
          Represents expression (constraintValue state.val wealth) ∧
          expressionCost C expression ≤ wealthExpressionCost state.val wealth C ⦄ := by
  apply spec_mono (implication_residual_spec state wealth
    (Std.Array.empty policy_invariant.StateConstraint).to_slice (Std.Array.empty num.Q).to_slice
    C (expressionCost C wealth.remainder) hwf (by simp [Std.Array.to_slice, Std.Array.empty])
    (by rfl) (by simp [Std.Array.to_slice, Std.Array.empty])
    (by simp [LinearKernel.SliceWF, Std.Array.to_slice, Std.Array.empty]) hslen
    (by simp [Std.Array.to_slice, Std.Array.empty]; omega)
    (by simp [Std.Array.to_slice, Std.Array.empty]; omega))
  intro result hresult
  cases result with
  | None => trivial
  | Some expression =>
    refine ⟨hresult.1, ?_, hresult.2.2.2.2⟩
    simpa [Std.Array.to_slice, Std.Array.empty] using hresult.2.2.2.1

def scalarSourceCost (bias : policy_residual.PolicyResidual) (rate : num.Q)
    (elapsed : Expression) (features : Slice Expression) (multipliers : Slice num.Q)
    (B C : Nat) : Nat :=
  expressionCost C bias.scalar + expressionCost B bias.scalar + qLimbs rate +
    expressionCost B elapsed + 6 + momentCost B features multipliers features.val.length

noncomputable def sourceBellmanValue (program : policy_invariant.InvariantProgram)
    (event : policy_invariant.InvariantEvent) (hwf : TransitionWF event.transition)
    (bias : policy_residual.PolicyResidual) (rate : num.Q) (direction : policy_bellman.BellmanDirection)
    (features : Slice Expression) (multipliers : Slice num.Q) (env : Std.Usize → ℚ) : ℝ :=
  let next := nativeNext event.updated.val event.transition hwf event.updated.val.length env
  (bellmanSign direction : ℝ) *
      (Real.log (constraintValue program.state.val program.wealth next : ℝ) -
        Real.log (constraintValue program.state.val program.wealth env : ℝ) -
        (absQ rate : ℝ) * (expressionValue event.transition.elapsed env : ℝ)) +
    value bias next - value bias env -
    (momentValue features multipliers features.val.length env : ℝ)

def BellmanResult (program : policy_invariant.InvariantProgram) (index : Std.Usize)
    (hevents : ∀ event ∈ program.events.val, TransitionWF event.transition)
    (bias : policy_residual.PolicyResidual) (rate : num.Q) (direction : policy_bellman.BellmanDirection)
    (features : Slice Expression) (multipliers : Slice num.Q) (B C D : Nat) :
    opt.Opt policy_residual.PolicyResidual → Prop
  | .None => True
  | .Some output => ∃ hi : index.val < program.events.val.length,
      let event := program.events.val[index.val]'hi
      StatePrefix program.dimension (alloc.vec.Vec.deref program.state) program.state.val.length ∧
      StateExpression program.state.val program.wealth.remainder ∧
      ObservableBias program.state.val bias ∧
      ExpressionInDimension program.dimension event.transition.elapsed ∧
      program.wealth.coefficients.val.length = program.state.val.length ∧
      features.val.length = multipliers.val.length ∧
      MomentPrefix program.dimension features multipliers features.val.length ∧
      ResidualWF output ∧
      expressionCost B output.scalar ≤ scalarSourceCost bias rate event.transition.elapsed
        features multipliers B C ∧
      output.logarithms.val.length = 2 + 2 * bias.logarithms.val.length ∧
      LogTermsResources output.logarithms.val B D ∧
      ∀ env, value output env = sourceBellmanValue program event
        (hevents event (List.getElem_mem hi)) bias rate direction features multipliers env

/-- Representation and machine workspace premises refer only to the supplied source
program and certificate syntax. They place no bound on a financial state or outcome. -/
structure BellmanResources (program : policy_invariant.InvariantProgram)
    (bias : policy_residual.PolicyResidual) (rate : num.Q)
    (features : Slice Expression) (multipliers : Slice num.Q) (B C D : Nat) : Prop where
  events_wf : ∀ event ∈ program.events.val, TransitionWF event.transition
  elapsed_wf : ∀ event ∈ program.events.val, ScalarExprWF event.transition.elapsed
  wealth : ConstraintResources program.wealth C
  bias_scalar : ScalarExprWF bias.scalar
  bias_logs : LogTermsResources bias.logarithms.val C D
  rate_wf : QWF rate
  features_wf : InputsWF features.val
  multipliers_wf : ∀ q ∈ multipliers.val, QWF q
  dimension_capacity : program.dimension.val < Usize.max
  state_length : program.state.val.length < Usize.max
  update_lengths : ∀ event ∈ program.events.val, event.updated.val.length < Usize.max
  posting_lengths : ∀ event ∈ program.events.val, ∀ path ∈ event.transition.coordinates.val,
    path.postings.val.length < Usize.max
  feature_length : features.val.length < Usize.max
  logarithm_capacity : 2 + 2 * bias.logarithms.val.length < Usize.max
  input_bound : B ≤ C
  successor_cost : ∀ event ∈ program.events.val,
    updateSourceCost B event.transition event.updated.val.length ≤ C + 1
  wealth_cost : wealthExpressionCost program.state.val program.wealth C ≤ D
  logarithm_coefficient_bound : 1 ≤ D
  arithmetic_capacity : 6 * C + 4 < Usize.max

/-- The actual extracted constructor produces precisely the source wealth/time/bias
residual over one simultaneous event. Its successful formula still requires the invariant
to establish positive source wealth and the law certificate to establish its sign. -/
theorem build_bellman_residual_spec (program : policy_invariant.InvariantProgram)
    (index : Std.Usize) (bias : policy_residual.PolicyResidual) (rate : num.Q)
    (direction : policy_bellman.BellmanDirection) (features : Slice Expression)
    (multipliers : Slice num.Q) (B C D : Nat)
    (resources : BellmanResources program bias rate features multipliers B C D) :
    policy_bellman.build_bellman_residual program index bias rate direction features multipliers
      ⦃ result => BellmanResult program index resources.events_wf bias rate direction
        features multipliers B C D result ⦄ := by
  unfold policy_bellman.build_bellman_residual
  by_cases hbad : index >= alloc.vec.Vec.len program.events
  · simp [hbad, BellmanResult]
  · rw [ite_eq_right hbad]
    have hi : index.val < program.events.val.length := by
      simpa [alloc.vec.Vec.len] using Nat.lt_of_not_ge hbad
    let event := program.events.val[index.val]'hi
    have hevent : event ∈ program.events.val := List.getElem_mem hi
    have hewf := resources.events_wf event hevent
    have hstateLength : (alloc.vec.Vec.deref program.state).val.length < Usize.max := by
      simpa [alloc.vec.Vec.deref] using resources.state_length
    have hlogLength : bias.logarithms.val.length < Usize.max := by
      have := resources.logarithm_capacity
      omega
    apply WP.spec_bind (state_indices_valid_spec program.dimension
      (alloc.vec.Vec.deref program.state) hstateLength)
    intro validState hvalidState
    cases validState with
    | false => simp [BellmanResult]
    | true =>
      simp only [↓reduceIte]
      have hstate : StatePrefix program.dimension (alloc.vec.Vec.deref program.state)
          program.state.val.length := by
        simpa only [vector_deref_values] using hvalidState.mp rfl
      apply WP.spec_bind (state_expression_spec program.wealth.remainder
        (alloc.vec.Vec.deref program.state) hstateLength)
      intro validWealth hvalidWealth
      cases validWealth with
      | false => simp [BellmanResult]
      | true =>
        simp only [↓reduceIte]
        have hwealthState : StateExpression program.state.val program.wealth.remainder := by
          simpa only [vector_deref_values] using hvalidWealth.mp rfl
        apply WP.spec_bind (observable_bias_spec bias (alloc.vec.Vec.deref program.state)
          hlogLength hstateLength)
        intro validBias hvalidBias
        cases validBias with
        | false => simp [BellmanResult]
        | true =>
          simp only [↓reduceIte, alloc.vec.Vec.index_slice_index]
          rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec program.events index hi)]
          simp only [ok_bind]
          have hbiasState : ObservableBias program.state.val bias := by
            simpa only [vector_deref_values] using hvalidBias.mp rfl
          apply WP.spec_bind (expression_in_dimension_spec event.transition.elapsed program.dimension)
          intro validElapsed hvalidElapsed
          cases validElapsed with
          | false => simp [BellmanResult]
          | true =>
            simp only [↓reduceIte]
            have helapsed := hvalidElapsed.mp rfl
            apply WP.spec_bind (event_substitution_spec program index hi hewf
              resources.dimension_capacity (resources.update_lengths event hevent)
              (resources.posting_lengths event hevent))
            intro subresult hsubresult
            cases subresult with
            | None => simp [BellmanResult]
            | Some substitution =>
              simp only [Std.lift, ok_bind]
              have hsub : SubstitutionsThrough program.dimension event.updated.val event.transition
                  hewf event.updated.val.length substitution := hsubresult
              have hinputs : ∀ input ∈ (alloc.vec.Vec.deref substitution).val,
                  expressionCost B input ≤ C + 1 := by
                intro input hinput
                exact le_trans (hsub.2.2.2 B input (by simpa only [vector_deref_values] using hinput))
                  (resources.successor_cost event hevent)
              have hin : InputsWF (alloc.vec.Vec.deref substitution).val := by
                simpa only [vector_deref_values] using hsub.2.1
              apply WP.spec_bind (wealth_expression_spec (alloc.vec.Vec.deref program.state)
                program.wealth C resources.wealth hstateLength resources.arithmetic_capacity)
              intro wealthResult hwealthResult
              cases wealthResult with
              | None => simp [BellmanResult]
              | Some wealth =>
                have hw : Represents wealth (constraintValue program.state.val program.wealth) := by
                  simpa only [vector_deref_values] using hwealthResult.2.1
                have hwc : expressionCost C wealth ≤ wealthExpressionCost
                    program.state.val program.wealth C := by
                  simpa only [vector_deref_values] using hwealthResult.2.2
                apply WP.spec_bind (PolicySubstitution.substitute_expression_spec wealth
                  (alloc.vec.Vec.deref substitution) hw.1 hin B C hinputs)
                intro nextWealthResult hnextWealthResult
                cases nextWealthResult with
                | None => simp [BellmanResult]
                | Some nextWealth =>
                  simp only [SubstitutionResult,
                    inputEnv_deref substitution hin hsub.2.1] at hnextWealthResult
                  apply WP.spec_bind (PolicySubstitution.substitute_expression_spec bias.scalar
                    (alloc.vec.Vec.deref substitution) resources.bias_scalar hin B C hinputs)
                  intro nextBiasResult hnextBiasResult
                  cases nextBiasResult with
                  | None => simp [BellmanResult]
                  | Some nextBias =>
                    simp only [SubstitutionResult,
                      inputEnv_deref substitution hin hsub.2.1] at hnextBiasResult
                    simp only [constant_expression_eq, FeeExpression.multiply_expression_eq,
                      subtract_expression_eq, ok_bind]
                    let time : Expression := .Mul (.Const rate) event.transition.elapsed
                    let difference : Expression := .Add nextBias (.Neg bias.scalar)
                    have htime : Represents time (fun env => absQ rate *
                        expressionValue event.transition.elapsed env) :=
                      represents_scaled rate event.transition.elapsed _ resources.rate_wf
                        (expression_represents _ (resources.elapsed_wf event hevent))
                    have hdifference : Represents difference (fun env =>
                        expressionValue bias.scalar (inputEnv substitution.val hsub.2.1 env) -
                          expressionValue bias.scalar env) := by
                      exact represents_subtract nextBias bias.scalar _ _ hnextBiasResult.1
                        (expression_represents _ resources.bias_scalar)
                    apply WP.spec_bind (directional_scalar_spec direction difference time
                      hdifference.1 htime.1 B)
                    intro signed hsigned
                    apply WP.spec_bind (subtract_moments_spec program.dimension signed features multipliers B
                      hsigned.1.1 resources.features_wf resources.multipliers_wf resources.feature_length)
                    intro scalarResult hscalarResult
                    cases scalarResult with
                    | None => simp [BellmanResult]
                    | Some scalar =>
                      have hwD : expressionCost B wealth ≤ D := le_trans
                        (expressionCost_mono wealth B C resources.input_bound)
                        (le_trans hwc resources.wealth_cost)
                      have hnwD : expressionCost B nextWealth ≤ D :=
                        le_trans hnextWealthResult.2 (le_trans hwc resources.wealth_cost)
                      apply WP.spec_bind (append_wealth_logarithms_spec direction wealth nextWealth B D
                        resources.logarithm_coefficient_bound hw.1 hnextWealthResult.1.1 hwD hnwD)
                      intro wealthLogs hwealthLogs
                      apply WP.spec_bind (append_bias_logarithms_spec bias
                        (alloc.vec.Vec.deref substitution) wealthLogs B C D resources.input_bound hin hinputs
                        resources.bias_logs hwealthLogs.2.1 hlogLength
                        (by simpa only [hwealthLogs.1] using resources.logarithm_capacity))
                      intro logResult hlogResult
                      cases logResult with
                      | None => simp [BellmanResult]
                      | Some logs =>
                        rw [spec_ok]
                        refine ⟨hi, hstate, hwealthState, hbiasState, helapsed, ?_,
                          hscalarResult.1, hscalarResult.2.1, ?_, ?_, ?_, hlogResult.2.1, ?_⟩
                        · simpa only [vector_deref_values] using hwealthResult.1
                        · exact ⟨hscalarResult.2.2.1.1,
                            fun term hterm => (hlogResult.2.1 term hterm).1⟩
                        · have hc := hscalarResult.2.2.2
                          have hnc := hnextBiasResult.2
                          have hsc := hsigned.2
                          dsimp only [time, difference, expressionCost] at hc hsc
                          change expressionCost B scalar ≤ scalarSourceCost bias rate
                            event.transition.elapsed features multipliers B C
                          unfold scalarSourceCost
                          omega
                        · simpa only [hwealthLogs.1] using hlogResult.1
                        · intro env
                          let next := nativeNext event.updated.val event.transition hewf
                            event.updated.val.length env
                          have hagree : ∀ coordinate ∈ program.state.val,
                              inputEnv substitution.val hsub.2.1 env coordinate = next coordinate := by
                            intro coordinate hcoordinate
                            apply substitution_environment program.dimension event.updated.val
                              event.transition hewf event.updated.val.length substitution hsub env coordinate
                            exact statePrefix_bounded program.dimension
                              (alloc.vec.Vec.deref program.state)
                              (by simpa only [vector_deref_values] using hstate) coordinate
                              (by simpa only [vector_deref_values] using hcoordinate)
                          have hbiasWF : ResidualWF bias :=
                            ⟨resources.bias_scalar, fun term hterm => (resources.bias_logs term hterm).1⟩
                          have hbiasAgreement := observable_bias_nonanticipating program.state.val bias
                            hbiasWF hbiasState (inputEnv substitution.val hsub.2.1 env) next hagree
                          have hwealthAgreement := constraintValue_state_agree program.state.val
                            program.wealth resources.wealth.2 hwealthState
                            (inputEnv substitution.val hsub.2.1 env) next hagree
                          have hwvalue := represents_value wealth _ hw env
                          have hnwvalue : expressionValue nextWealth env =
                              constraintValue program.state.val program.wealth next := by
                            rw [represents_value nextWealth _ hnextWealthResult.1 env,
                              represents_value wealth _ hw, hwealthAgreement]
                          have hsv := represents_value scalar _ hscalarResult.2.2.1 env
                          have hsignedv := represents_value signed _ hsigned.1 env
                          have hdv := represents_value difference _ hdifference env
                          have htv := represents_value time _ htime env
                          have hlv := hlogResult.2.2 env
                          simp only [inputEnv_deref substitution hin hsub.2.1] at hlv
                          have hwlv := hwealthLogs.2.2 env
                          change (expressionValue scalar env : ℝ) + logarithmsValue logs.val env =
                            sourceBellmanValue program event hewf bias rate direction features multipliers env
                          rw [hsv, hsignedv, hdv, htv, hlv, hwlv, hwvalue, hnwvalue]
                          simp only [biasLogDelta, List.take_length] at *
                          dsimp only [sourceBellmanValue]
                          simp only [Rat.cast_sub, Rat.cast_mul]
                          dsimp only [value] at hbiasAgreement ⊢
                          dsimp only [next] at hbiasAgreement hwealthAgreement
                          dsimp only [next]
                          linear_combination hbiasAgreement

section JointLaw

open MeasureTheory SemArb.World.PolicyMomentDual

variable {Ω : Type*} [MeasurableSpace Ω] {J : Type*} [Fintype J]

theorem nonnegative_moment_dual (moments multipliers : J → ℝ)
    (hm : ∀ j, 0 ≤ moments j) (hl : ∀ j, 0 ≤ multipliers j) :
    0 ≤ dualValue multipliers moments :=
  Finset.sum_nonneg (fun j _ => mul_nonneg (hl j) (hm j))

/-- Source moment inequalities are integrated under one joint law. A proof cover may
establish this pointwise residual without replacing the source support by its cells. -/
theorem source_bellman_lower (μ : Measure Ω) (support : Set Ω)
    (features : J → Ω → ℝ) (moments multipliers : J → ℝ)
    (gain currentBias nextBias elapsed : Ω → ℝ) (rate : ℝ)
    (law : JointMomentLaw μ support features moments)
    (hg : Integrable gain μ) (hc : Integrable currentBias μ)
    (hn : Integrable nextBias μ) (ht : Integrable elapsed μ)
    (hm : ∀ j, 0 ≤ moments j) (hl : ∀ j, 0 ≤ multipliers j)
    (hpoint : ∀ world ∈ support,
      0 ≤ gain world - rate * elapsed world + nextBias world - currentBias world -
        featureCombination features multipliers world) :
    rate * (∫ world, elapsed world ∂μ) + (∫ world, currentBias world ∂μ) -
      (∫ world, nextBias world ∂μ) ≤ ∫ world, gain world ∂μ := by
  apply bellman_lower μ support features moments multipliers gain currentBias nextBias elapsed rate
    law hg hc hn ht
  · intro world hworld
    have h := hpoint world hworld
    dsimp only [bellmanResidual]
    linarith
  · exact nonnegative_moment_dual moments multipliers hm hl

/-- The upper constructor uses rate*time - gain + h' - h. Its bias has the opposite
orientation from the lower bound's finite-horizon correction. -/
theorem source_bellman_upper (μ : Measure Ω) (support : Set Ω)
    (features : J → Ω → ℝ) (moments multipliers : J → ℝ)
    (gain currentBias nextBias elapsed : Ω → ℝ) (rate : ℝ)
    (law : JointMomentLaw μ support features moments)
    (hg : Integrable gain μ) (hc : Integrable currentBias μ)
    (hn : Integrable nextBias μ) (ht : Integrable elapsed μ)
    (hm : ∀ j, 0 ≤ moments j) (hl : ∀ j, 0 ≤ multipliers j)
    (hpoint : ∀ world ∈ support,
      0 ≤ rate * elapsed world - gain world + nextBias world - currentBias world -
        featureCombination features multipliers world) :
    (∫ world, gain world ∂μ) ≤ rate * (∫ world, elapsed world ∂μ) +
      (∫ world, nextBias world ∂μ) - (∫ world, currentBias world ∂μ) := by
  have h := source_bellman_lower μ support features moments multipliers
    (fun world => -gain world) currentBias nextBias elapsed (-rate) law hg.neg hc hn ht hm hl
    (by intro world hworld; have hp := hpoint world hworld; linarith)
  simp only [integral_neg, neg_mul] at h
  linarith

end JointLaw

end SemArb.Realization.PolicySourceBellman
