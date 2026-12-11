import SemArb.Realization.PolicyEventUpdate
import SemArb.Realization.PolicyStateCost
import SemArb.Realization.FeeExpression
import SemArb.Realization.StructuralEquality
import SemArb.World.PolicyMap

/-! Native key equality and map substitution retain one original environment. Equal keys
share their original lookup and receive all simultaneous increments; distinct keys remain
distinct regardless of how the source expressions are represented. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace SemArb.Realization.PolicyMapSubstitution

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.LinearKernel
open SemArb.Realization.PolicyOperator SemArb.Realization.PolicyInvariant
open SemArb.Realization.PolicyEvent SemArb.Realization.PolicyEventUpdate
open SemArb.Realization.PolicySubstitution SemArb.Realization.PolicyStateCost
open SemArb.Realization.PolicyState
open scoped BigOperators

attribute [local instance] Classical.propDecidable

theorem multiply_eq (left right : Expression) :
    policy_map.multiply left right = ok (.Mul left right) := by
  simp [policy_map.multiply, expression_clone_eq]

theorem input_eq (coordinate : Std.Usize) :
    policy_map.input coordinate = ok (.Input coordinate) := rfl

theorem nested_comparison_equality (left right : ℚ) :
    (if left ≤ right then if right ≤ left then (1 : ℚ) else 0 else 0) =
      if left = right then 1 else 0 := by
  by_cases same : left = right
  · simp [same]
  · by_cases ordered : left ≤ right
    · have reverse : ¬right ≤ left := fun h => same (le_antisymm ordered h)
      simp [same, ordered, reverse]
    · simp [same, ordered]

/-- The fast structural-equality branch and the two exact scalar comparisons implement
the same native value equality, including expressions with different source syntax. -/
theorem scalar_equal_spec (left right : Expression) (B : Nat)
    (hl : ScalarExprWF left) (hr : ScalarExprWF right) :
    policy_map.scalar_equal left right ⦃ output =>
      Represents output (fun env => if expressionValue left env = expressionValue right env then 1 else 0) ∧
      expressionCost B output ≤ 2 * (expressionCost B left + expressionCost B right) + 6 ⦄ := by
  unfold policy_map.scalar_equal
  apply WP.spec_bind (StructuralEquality.scalar_expr_eq_spec left right)
  intro same hsame
  cases same with
  | true =>
    simp only [↓reduceIte]
    apply WP.spec_bind q_one_spec
    rintro one ⟨hone, howf, hos⟩
    simp only [constant_expression_eq, spec_ok]
    refine ⟨represents_congr _ _ _ (FeeExpression.represents_constant one howf) ?_, ?_⟩
    · intro env
      simp [hsame.mp rfl, hone]
    · simp only [expressionCost]
      omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, expression_clone_eq, ok_bind]
    apply WP.spec_bind q_one_spec
    rintro one ⟨hone, howf, hos⟩
    simp only [constant_expression_eq, ok_bind]
    apply WP.spec_bind q_zero_spec
    rintro zero ⟨hzero, hzwf, hzs⟩
    simp only [spec_ok]
    have hrep := FeeExpression.represents_conditional left right
      (.IfLe right left (.Const one) (.Const zero)) (.Const zero) _ _ _ _
      (expression_represents left hl) (expression_represents right hr)
      (FeeExpression.represents_conditional right left (.Const one) (.Const zero) _ _ _ _
        (expression_represents right hr) (expression_represents left hl)
        (FeeExpression.represents_constant one howf) (FeeExpression.represents_constant zero hzwf))
      (FeeExpression.represents_constant zero hzwf)
    refine ⟨represents_congr _ _ _ hrep ?_, ?_⟩
    · intro env
      simp only [hone, hzero]
      exact nested_comparison_equality _ _
    · simp only [expressionCost]
      omega

def expressionAt (expressions : List Expression) (index : Nat) : Expression :=
  expressions.getD index (.Const .Zero)

noncomputable def keyValues (expressions : List Expression) (env : Std.Usize → ℚ) : List ℚ :=
  expressions.map (fun expression => expressionValue expression env)

def KeyAgreement (left right : List Expression) (count : Nat) (env : Std.Usize → ℚ) : Prop :=
  ∀ index, index < count →
    expressionValue (expressionAt left index) env = expressionValue (expressionAt right index) env

theorem key_agreement_succ (left right : List Expression) (count : Nat) (env : Std.Usize → ℚ) :
    KeyAgreement left right (count + 1) env ↔ KeyAgreement left right count env ∧
      expressionValue (expressionAt left count) env = expressionValue (expressionAt right count) env := by
  constructor
  · intro h
    exact ⟨fun index hi => h index (by omega), h count (by omega)⟩
  · rintro ⟨h, last⟩ index hi
    by_cases same : index = count
    · simpa only [same] using last
    · exact h index (by omega)

theorem key_values_equal_iff (left right : List Expression) (same_length : left.length = right.length)
    (env : Std.Usize → ℚ) :
    keyValues left env = keyValues right env ↔ KeyAgreement left right left.length env := by
  constructor
  · intro same index hi
    have hr : index < right.length := by omega
    have hlv : index < (keyValues left env).length := by simpa [keyValues] using hi
    have hrv : index < (keyValues right env).length := by simpa [keyValues] using hr
    have h := congrArg (fun values : List ℚ => values.getD index 0) same
    rw [List.getD_eq_getElem _ _ hlv, List.getD_eq_getElem _ _ hrv] at h
    simpa only [keyValues, List.getElem_map, expressionAt, List.getD_eq_getElem _ _ hi,
      List.getD_eq_getElem _ _ hr] using h
  · intro same
    apply List.ext_getElem
    · simpa [keyValues] using same_length
    · intro index hl hr
      have hi : index < left.length := by simpa [keyValues] using hl
      have hj : index < right.length := by simpa [keyValues] using hr
      simpa only [keyValues, List.getElem_map, expressionAt, List.getD_eq_getElem _ _ hi,
        List.getD_eq_getElem _ _ hj] using same index hi

def keyComparisonCost (B : Nat) (left right : List Expression) (count : Nat) : Nat :=
  2 + ∑ index ∈ Finset.range count,
    (2 * (expressionCost B (expressionAt left index) + expressionCost B (expressionAt right index)) + 7)

theorem key_comparison_cost_succ (B : Nat) (left right : List Expression) (count : Nat) :
    keyComparisonCost B left right (count + 1) = keyComparisonCost B left right count +
      2 * (expressionCost B (expressionAt left count) + expressionCost B (expressionAt right count)) + 7 := by
  simp only [keyComparisonCost, Finset.sum_range_succ]
  omega

theorem indicator_conjunction (P Q : Prop) :
    (if P then (1 : ℚ) else 0) * (if Q then 1 else 0) = if P ∧ Q then 1 else 0 := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq]

theorem map_key_equal_loop_spec (left right : Slice Expression) (B : Nat)
    (hl : InputsWF left.val) (hr : InputsWF right.val) (hlen : left.val.length = right.val.length)
    (hcap : left.val.length < Usize.max) (initial : Expression)
    (hi : Represents initial (fun _ => 1)) (his : expressionCost B initial ≤ 2) :
    policy_map.map_key_equal_loop left right initial 0#usize ⦃ output =>
      Represents output (fun env => if KeyAgreement left.val right.val left.val.length env then 1 else 0) ∧
      expressionCost B output ≤ keyComparisonCost B left.val right.val left.val.length ⦄ := by
  unfold policy_map.map_key_equal_loop
  apply loop.spec_decr_nat
    (measure := fun s : Expression × Std.Usize => left.val.length - s.2.val)
    (inv := fun s => s.2.val ≤ left.val.length ∧
      Represents s.1 (fun env => if KeyAgreement left.val right.val s.2.val env then 1 else 0) ∧
      expressionCost B s.1 ≤ keyComparisonCost B left.val right.val s.2.val)
  · rintro ⟨current, index⟩ ⟨hile, hcurrent, hcost⟩
    dsimp only at *
    unfold policy_map.map_key_equal_loop.body
    by_cases hlt : index < Slice.len left
    · rw [ite_eq_left hlt]
      have hit : index.val < left.val.length := by simpa [Slice.len] using hlt
      have hir : index.val < right.val.length := by omega
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec left index hit)]
      simp only [ok_bind]
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec right index hir)]
      simp only [ok_bind]
      apply WP.spec_bind (scalar_equal_spec _ _ B (hl _ (List.getElem_mem hit)) (hr _ (List.getElem_mem hir)))
      rintro comparison ⟨hcomparison, hcomparisonCost⟩
      simp only [multiply_eq, ok_bind]
      apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
      intro next hnext
      have hn : next.val = index.val + 1 := by simpa using hnext
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
      · refine represents_congr _ _ _ (FeeExpression.represents_multiply current comparison _ _
          hcurrent hcomparison) ?_
        intro env
        simp only [hn, key_agreement_succ, expressionAt, List.getD_eq_getElem _ _ hit,
          List.getD_eq_getElem _ _ hir]
        by_cases first : KeyAgreement left.val right.val index.val env <;>
          by_cases last : expressionValue (left.val[index.val]'hit) env =
            expressionValue (right.val[index.val]'hir) env <;> simp [first, last]
      · rw [hn, key_comparison_cost_succ]
        simp only [expressionCost, expressionAt, List.getD_eq_getElem _ _ hit,
          List.getD_eq_getElem _ _ hir]
        omega
    · rw [ite_eq_right hlt, spec_ok]
      have hend : index.val = left.val.length := by
        have : ¬index.val < left.val.length := by simpa [Slice.len] using hlt
        omega
      simpa only [hend] using And.intro hcurrent hcost
  · refine ⟨by simp, ?_, ?_⟩
    · exact represents_congr initial _ _ hi (by intro env; simp [KeyAgreement])
    · simpa [keyComparisonCost] using his

/-- A tuple comparison is exact for native rational key values. Unequal tuple dimensions
are rejected instead of being padded, truncated or compared by a hash. -/
theorem map_key_equal_spec (left right : Slice Expression) (B : Nat)
    (hl : InputsWF left.val) (hr : InputsWF right.val) (hcap : left.val.length < Usize.max) :
    policy_map.map_key_equal left right ⦃ result => match result with
      | .None => left.val.length ≠ right.val.length
      | .Some output => left.val.length = right.val.length ∧
          Represents output (fun env => if keyValues left.val env = keyValues right.val env then 1 else 0) ∧
          expressionCost B output ≤ keyComparisonCost B left.val right.val left.val.length ⦄ := by
  unfold policy_map.map_key_equal
  by_cases hbad : Slice.len left != Slice.len right
  · rw [ite_eq_left hbad, spec_ok]
    simpa [Slice.len] using hbad
  · rw [ite_eq_right hbad]
    have hlen : left.val.length = right.val.length := by simpa [Slice.len] using hbad
    apply WP.spec_bind q_one_spec
    rintro one ⟨hone, howf, hos⟩
    simp only [constant_expression_eq, ok_bind]
    apply WP.spec_bind (map_key_equal_loop_spec left right B hl hr hlen hcap (.Const one)
      (represents_congr _ _ _ (FeeExpression.represents_constant one howf) (by intro env; exact hone))
      (by simp only [expressionCost]; omega))
    rintro output ⟨houtput, hcost⟩
    rw [spec_ok]
    refine ⟨hlen, represents_congr _ _ _ houtput ?_, hcost⟩
    intro env
    simp only [← key_values_equal_iff left.val right.val hlen env]

theorem identity_spec (dimension : Std.Usize) (hcap : dimension.val < Usize.max) :
    policy_map.identity dimension ⦃ result => IdentityVector result dimension.val ⦄ := by
  simpa only [policy_map.identity, policy_map.identity_loop, policy_map.identity_loop.body,
    input_eq, ok_bind, policy_invariant.event_update_loop0, policy_invariant.event_update_loop0.body]
    using identity_substitution_spec dimension hcap

theorem values_at_spec (access : policy_map.MapAccess) (hcap : access.values.val.length < Usize.max) :
    policy_map.values_at access ⦃ result => result.val = access.values.val.map amount.ScalarExpr.Input ⦄ := by
  unfold policy_map.values_at policy_map.values_at_loop
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec Expression × Std.Usize => access.values.val.length - s.2.val)
    (inv := fun s => s.2.val ≤ access.values.val.length ∧
      s.1.val = (access.values.val.take s.2.val).map amount.ScalarExpr.Input)
  · rintro ⟨current, index⟩ ⟨hile, hcurrent⟩
    dsimp only at *
    unfold policy_map.values_at_loop.body
    by_cases hlt : index < alloc.vec.Vec.len access.values
    · rw [ite_eq_left hlt]
      have hi : index.val < access.values.val.length := by simpa [alloc.vec.Vec.len] using hlt
      simp only [alloc.vec.Vec.index_slice_index]
      rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec access.values index hi)]
      simp only [ok_bind, input_eq]
      apply WP.spec_bind (alloc.vec.Vec.push_spec current (.Input (access.values.val[index.val]'hi))
        (by simp only [hcurrent, List.length_map, List.length_take]; omega))
      intro next hnext
      apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
      intro index' hindex'
      have hv : index'.val = index.val + 1 := by simpa using hindex'
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      simp only [hnext, hcurrent, hv, List.take_succ_eq_append_getElem hi,
        List.map_append, List.map_singleton]
    · rw [ite_eq_right hlt, spec_ok]
      have hend : index.val = access.values.val.length := by
        have : ¬index.val < access.values.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      simpa only [hend, List.take_length] using hcurrent
  · simp

def bindExpressions (coordinates : List Std.Usize) (values initial : List Expression) : Nat → List Expression
  | 0 => initial
  | count + 1 => (bindExpressions coordinates values initial count).set
      (coordinates.getD count 0#usize).val (expressionAt values count)

theorem bind_expressions_length (coordinates : List Std.Usize) (values initial : List Expression)
    (count : Nat) : (bindExpressions coordinates values initial count).length = initial.length := by
  induction count with
  | zero => rfl
  | succ count ih => simpa only [bindExpressions, List.length_set] using ih

def BindingResult (coordinates : List Std.Usize) (values initial : List Expression)
    (output : alloc.vec.Vec Expression) : Prop :=
  output.val.length = initial.length ∧
  output.val = bindExpressions coordinates values initial values.length ∧
  ∀ expression ∈ output.val, expression ∈ initial ∨ expression ∈ values

/-- Binding copies original expressions into their declared coordinates. Its only
preconditions are array shape and index capacities, which map coordinate validation earns.
No expression is evaluated in a partially modified environment. -/
theorem bind_coordinates_spec (coordinates : Slice Std.Usize) (values : Slice Expression)
    (initial : alloc.vec.Vec Expression)
    (hshape : coordinates.val.length = values.val.length)
    (hvalid : ∀ coordinate ∈ coordinates.val, coordinate.val < initial.val.length)
    (hcap : values.val.length < Usize.max) :
    policy_map.bind_coordinates coordinates values initial ⦃ result => match result with
      | .None => False
      | .Some output => BindingResult coordinates.val values.val initial.val output ⦄ := by
  unfold policy_map.bind_coordinates
  have hlength : Slice.len coordinates = Slice.len values :=
    UScalar.eq_of_val_eq (by simpa [Slice.len] using hshape)
  simp only [hlength, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  unfold policy_map.bind_coordinates_loop
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec Expression × Std.Usize => values.val.length - s.2.val)
    (inv := fun s => s.2.val ≤ values.val.length ∧
      s.1.val.length = initial.val.length ∧
      s.1.val = bindExpressions coordinates.val values.val initial.val s.2.val ∧
      ∀ expression ∈ s.1.val, expression ∈ initial.val ∨ expression ∈ values.val)
  · rintro ⟨current, index⟩ ⟨hile, hcurrentLength, hcurrent, hmembers⟩
    dsimp only at *
    unfold policy_map.bind_coordinates_loop.body
    by_cases hlt : index < Slice.len values
    · rw [ite_eq_left hlt]
      have hi : index.val < values.val.length := by simpa [Slice.len] using hlt
      have hic : index.val < coordinates.val.length := by omega
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec coordinates index hic)]
      simp only [ok_bind]
      have hcoordinate := hvalid (coordinates.val[index.val]'hic) (List.getElem_mem hic)
      have hbound : (coordinates.val[index.val]'hic).val < current.val.length := by omega
      have hgood : ¬coordinates.val[index.val]'hic >= alloc.vec.Vec.len current := by
        simpa [alloc.vec.Vec.len] using not_le.mpr hbound
      rw [ite_eq_right hgood]
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec values index hi)]
      simp only [ok_bind, expression_clone_eq]
      rw [vector_index_mut_eq current (coordinates.val[index.val]'hic) hbound]
      simp only [ok_bind]
      apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
      intro next hnext
      have hv : next.val = index.val + 1 := by simpa using hnext
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_, ?_, ?_⟩, by omega⟩
      · simpa [alloc.vec.Vec.set_val_eq] using hcurrentLength
      · simp only [alloc.vec.Vec.set_val_eq, hv, bindExpressions, hcurrent, expressionAt,
          List.getD_eq_getElem _ _ hic, List.getD_eq_getElem _ _ hi]
      · intro expression hmember
        simp only [alloc.vec.Vec.set_val_eq] at hmember
        rcases member_set _ _ _ expression hmember with same | before
        · exact Or.inr (by simpa only [same] using List.getElem_mem hi)
        · exact hmembers expression before
    · rw [ite_eq_right hlt, spec_ok]
      have hend : index.val = values.val.length := by
        have : ¬index.val < values.val.length := by simpa [Slice.len] using hlt
        omega
      exact ⟨hcurrentLength, by simpa only [hend] using hcurrent, hmembers⟩
  · exact ⟨by simp, rfl, rfl, fun expression hmember => Or.inl hmember⟩

theorem binding_wf (coordinates : List Std.Usize) (values initial : List Expression)
    (output : alloc.vec.Vec Expression) (binding : BindingResult coordinates values initial output)
    (hi : InputsWF initial) (hv : InputsWF values) : InputsWF output.val := by
  intro expression hmember
  rcases binding.2.2 expression hmember with original | replacement
  · exact hi expression original
  · exact hv expression replacement

theorem binding_cost (coordinates : List Std.Usize) (values initial : List Expression)
    (output : alloc.vec.Vec Expression) (binding : BindingResult coordinates values initial output)
    (B C : Nat) (hi : ∀ expression ∈ initial, expressionCost B expression ≤ C)
    (hv : ∀ expression ∈ values, expressionCost B expression ≤ C) :
    ∀ expression ∈ output.val, expressionCost B expression ≤ C := by
  intro expression hmember
  rcases binding.2.2 expression hmember with original | replacement
  · exact hi expression original
  · exact hv expression replacement

def CellBindingResult (schema : policy_map.MapSchema) (key values initial : List Expression)
    (output : alloc.vec.Vec Expression) : Prop :=
  output.val.length = initial.length ∧
  output.val = bindExpressions schema.values.val values
    (bindExpressions schema.key.val key initial key.length) values.length ∧
  ∀ expression ∈ output.val, expression ∈ initial ∨ expression ∈ key ∨ expression ∈ values

theorem bind_map_cell_spec (schema : policy_map.MapSchema) (key values : Slice Expression)
    (initial : alloc.vec.Vec Expression)
    (hkshape : schema.key.val.length = key.val.length)
    (hvshape : schema.values.val.length = values.val.length)
    (hkvalid : ∀ coordinate ∈ schema.key.val, coordinate.val < initial.val.length)
    (hvvalid : ∀ coordinate ∈ schema.values.val, coordinate.val < initial.val.length)
    (hkcap : key.val.length < Usize.max) (hvcap : values.val.length < Usize.max) :
    policy_map.bind_map_cell schema key values initial ⦃ result => match result with
      | .None => False
      | .Some output => CellBindingResult schema key.val values.val initial.val output ⦄ := by
  unfold policy_map.bind_map_cell
  apply WP.spec_bind (bind_coordinates_spec (alloc.vec.Vec.deref schema.key) key initial
    (by simpa [alloc.vec.Vec.deref] using hkshape)
    (by simpa [alloc.vec.Vec.deref] using hkvalid) hkcap)
  intro keyResult hkey
  cases keyResult with
  | None => exact False.elim hkey
  | Some boundKey =>
    refine spec_mono (bind_coordinates_spec (alloc.vec.Vec.deref schema.values) values boundKey
      (by simpa [alloc.vec.Vec.deref] using hvshape)
      (by
        intro coordinate hmember
        rw [hkey.1]
        exact hvvalid coordinate (by simpa [alloc.vec.Vec.deref] using hmember)) hvcap) ?_
    intro result hresult
    cases result with
    | None => exact False.elim hresult
    | Some output =>
      refine ⟨hresult.1.trans hkey.1, ?_, ?_⟩
      · simpa only [alloc.vec.Vec.deref, Slice.from_val, hkey.2.1] using hresult.2.1
      · intro expression hmember
        rcases hresult.2.2 expression hmember with fromKey | fromValues
        · rcases hkey.2.2 expression fromKey with original | fromKey
          · exact Or.inl original
          · exact Or.inr (Or.inl fromKey)
        · exact Or.inr (Or.inr fromValues)

theorem cell_binding_wf (schema : policy_map.MapSchema) (key values initial : List Expression)
    (output : alloc.vec.Vec Expression) (binding : CellBindingResult schema key values initial output)
    (hi : InputsWF initial) (hk : InputsWF key) (hv : InputsWF values) : InputsWF output.val := by
  intro expression hmember
  rcases binding.2.2 expression hmember with original | fromKey | fromValues
  · exact hi expression original
  · exact hk expression fromKey
  · exact hv expression fromValues

theorem cell_binding_cost (schema : policy_map.MapSchema) (key values initial : List Expression)
    (output : alloc.vec.Vec Expression) (binding : CellBindingResult schema key values initial output)
    (B C : Nat) (hi : ∀ expression ∈ initial, expressionCost B expression ≤ C)
    (hk : ∀ expression ∈ key, expressionCost B expression ≤ C)
    (hv : ∀ expression ∈ values, expressionCost B expression ≤ C) :
    ∀ expression ∈ output.val, expressionCost B expression ≤ C := by
  intro expression hmember
  rcases binding.2.2 expression hmember with original | fromKey | fromValues
  · exact hi expression original
  · exact hk expression fromKey
  · exact hv expression fromValues

noncomputable def expressionEnvironment (expressions : List Expression) (env : Std.Usize → ℚ)
    (coordinate : Std.Usize) : ℚ :=
  match expressions[coordinate.val]? with
  | none => 0
  | some expression => expressionValue expression env

theorem input_env_expression_environment (expressions : List Expression) (hwf : InputsWF expressions)
    (env : Std.Usize → ℚ) : inputEnv expressions hwf env = expressionEnvironment expressions env := by
  funext coordinate
  by_cases hi : coordinate.val < expressions.length
  · simp only [inputEnv, dite_eq_left hi, expressionEnvironment, List.getElem?_eq_getElem hi,
      expressionValue, dite_eq_left (hwf _ (List.getElem_mem hi))]
  · simp only [inputEnv, dite_eq_right hi, expressionEnvironment,
      List.getElem?_eq_none (Nat.le_of_not_gt hi)]

theorem expression_environment_set (expressions : List Expression) (index : Std.Usize)
    (added : Expression) (hi : index.val < expressions.length) (env : Std.Usize → ℚ)
    (coordinate : Std.Usize) :
    expressionEnvironment (expressions.set index.val added) env coordinate =
      if coordinate = index then expressionValue added env else expressionEnvironment expressions env coordinate := by
  by_cases hc : coordinate.val < expressions.length
  · have hcset : coordinate.val < (expressions.set index.val added).length := by simpa using hc
    simp only [expressionEnvironment, List.getElem?_eq_getElem hcset, List.getElem?_eq_getElem hc,
      List.getElem_set]
    by_cases same : coordinate = index
    · subst coordinate
      simp
    · have hne : index.val ≠ coordinate.val := by
        intro equal
        exact same (UScalar.eq_of_val_eq equal.symm)
      simp [same, hne]
  · have hcset : ¬coordinate.val < (expressions.set index.val added).length := by simpa using hc
    have different : coordinate ≠ index := by
      intro same
      subst coordinate
      exact hc hi
    simp only [expressionEnvironment, List.getElem?_eq_none (Nat.le_of_not_gt hcset),
      List.getElem?_eq_none (Nat.le_of_not_gt hc), ite_eq_right different]

noncomputable def overrideEnvironment (coordinates : List Std.Usize) (values : List Expression)
    (env original : Std.Usize → ℚ) : Nat → (Std.Usize → ℚ)
  | 0 => original
  | count + 1 => fun coordinate =>
      if coordinate = coordinates.getD count 0#usize then expressionValue (expressionAt values count) env
      else overrideEnvironment coordinates values env original count coordinate

/-- Every replacement is interpreted in env, even when it names another replaced
coordinate. The increment source is simultaneous; binding never evaluates a new lookup. -/
theorem bind_expressions_environment (coordinates : List Std.Usize) (values initial : List Expression)
    (count : Nat) (hcount : count ≤ coordinates.length)
    (hvalid : ∀ coordinate ∈ coordinates, coordinate.val < initial.length)
    (env : Std.Usize → ℚ) :
    expressionEnvironment (bindExpressions coordinates values initial count) env =
      overrideEnvironment coordinates values env (expressionEnvironment initial env) count := by
  induction count with
  | zero => rfl
  | succ count ih =>
    have hi : count < coordinates.length := by omega
    have hcoordinate : (coordinates.getD count 0#usize).val < initial.length := by
      rw [List.getD_eq_getElem _ _ hi]
      exact hvalid _ (List.getElem_mem hi)
    have hbound : (coordinates.getD count 0#usize).val <
        (bindExpressions coordinates values initial count).length := by
      simpa only [bind_expressions_length] using hcoordinate
    funext coordinate
    simp only [bindExpressions, overrideEnvironment, expression_environment_set _ _ _ hbound,
      ih (by omega)]

theorem binding_environment (coordinates : List Std.Usize) (values initial : List Expression)
    (output : alloc.vec.Vec Expression) (binding : BindingResult coordinates values initial output)
    (hshape : coordinates.length = values.length)
    (hvalid : ∀ coordinate ∈ coordinates, coordinate.val < initial.length)
    (hwf : InputsWF output.val) (env : Std.Usize → ℚ) :
    inputEnv output.val hwf env =
      overrideEnvironment coordinates values env (expressionEnvironment initial env) values.length := by
  rw [input_env_expression_environment, binding.2.1]
  exact bind_expressions_environment coordinates values initial values.length (by omega) hvalid env

theorem cell_binding_environment (schema : policy_map.MapSchema) (key values initial : List Expression)
    (output : alloc.vec.Vec Expression) (binding : CellBindingResult schema key values initial output)
    (hkshape : schema.key.val.length = key.length) (hvshape : schema.values.val.length = values.length)
    (hkvalid : ∀ coordinate ∈ schema.key.val, coordinate.val < initial.length)
    (hvvalid : ∀ coordinate ∈ schema.values.val, coordinate.val < initial.length)
    (hwf : InputsWF output.val) (env : Std.Usize → ℚ) :
    inputEnv output.val hwf env = overrideEnvironment schema.values.val values env
      (overrideEnvironment schema.key.val key env (expressionEnvironment initial env) key.length) values.length := by
  rw [input_env_expression_environment, binding.2.1,
    bind_expressions_environment schema.values.val values _ values.length (by omega)
      (by simpa only [bind_expressions_length] using hvvalid) env,
    bind_expressions_environment schema.key.val key initial key.length (by omega) hkvalid env]

def AccessRepresentation (access : policy_map.MapAccess) : Prop :=
  InputsWF access.key.val ∧ InputsWF access.increments.val

def AccessShape (chosen access : policy_map.MapAccess) : Prop :=
  access.key.val.length = chosen.key.val.length ∧
  access.values.val.length = chosen.values.val.length ∧
  access.increments.val.length = chosen.values.val.length

noncomputable def selectedIncrement (accesses : List policy_map.MapAccess)
    (chosen : policy_map.MapAccess) (component index : Nat) (env : Std.Usize → ℚ) : ℚ :=
  let access := accesses.getD index chosen
  if keyValues chosen.key.val env = keyValues access.key.val env then
    expressionValue (expressionAt access.increments.val component) env else 0

noncomputable def nextComponentValue (accesses : List policy_map.MapAccess)
    (chosen : policy_map.MapAccess) (component count : Nat) (env : Std.Usize → ℚ) : ℚ :=
  env (chosen.values.val.getD component 0#usize) +
    ∑ index ∈ Finset.range count, selectedIncrement accesses chosen component index env

def nextComponentCost (B : Nat) (accesses : List policy_map.MapAccess)
    (chosen : policy_map.MapAccess) (component count : Nat) : Nat :=
  B + 1 + ∑ index ∈ Finset.range count,
    let access := accesses.getD index chosen
    keyComparisonCost B chosen.key.val access.key.val chosen.key.val.length +
      expressionCost B (expressionAt access.increments.val component) + 2

theorem next_component_cost_succ (B : Nat) (accesses : List policy_map.MapAccess)
    (chosen : policy_map.MapAccess) (component count : Nat) :
    nextComponentCost B accesses chosen component (count + 1) =
      nextComponentCost B accesses chosen component count +
        keyComparisonCost B chosen.key.val (accesses.getD count chosen).key.val chosen.key.val.length +
        expressionCost B (expressionAt (accesses.getD count chosen).increments.val component) + 2 := by
  simp only [nextComponentCost, Finset.sum_range_succ]
  omega

/-- The selected cell receives every original increment whose exact native key agrees.
All summands use the same environment, so a repeated access does not read a prior update. -/
theorem next_component_spec (accesses : Slice policy_map.MapAccess) (chosen : policy_map.MapAccess)
    (component : Std.Usize) (B : Nat)
    (hcomponent : component.val < chosen.values.val.length)
    (hchosen : InputsWF chosen.key.val)
    (hsource : ∀ access ∈ accesses.val, AccessRepresentation access ∧ AccessShape chosen access)
    (hcap : accesses.val.length < Usize.max) (hkcap : chosen.key.val.length < Usize.max) :
    policy_map.next_component accesses chosen component ⦃ result => match result with
      | .None => False
      | .Some output =>
          Represents output (nextComponentValue accesses.val chosen component.val accesses.val.length) ∧
          expressionCost B output ≤ nextComponentCost B accesses.val chosen component.val accesses.val.length ⦄ := by
  unfold policy_map.next_component
  have hgood : ¬component >= alloc.vec.Vec.len chosen.values := by
    simpa [alloc.vec.Vec.len] using not_le.mpr hcomponent
  rw [ite_eq_right hgood]
  simp only [alloc.vec.Vec.index_slice_index]
  rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec chosen.values component hcomponent)]
  simp only [ok_bind, input_eq]
  unfold policy_map.next_component_loop
  apply loop.spec_decr_nat
    (measure := fun s : Expression × Std.Usize => accesses.val.length - s.2.val)
    (inv := fun s => s.2.val ≤ accesses.val.length ∧
      Represents s.1 (nextComponentValue accesses.val chosen component.val s.2.val) ∧
      expressionCost B s.1 ≤ nextComponentCost B accesses.val chosen component.val s.2.val)
  · rintro ⟨current, index⟩ ⟨hile, hcurrent, hcost⟩
    dsimp only at *
    unfold policy_map.next_component_loop.body
    by_cases hlt : index < Slice.len accesses
    · rw [ite_eq_left hlt]
      have hi : index.val < accesses.val.length := by simpa [Slice.len] using hlt
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec accesses index hi)]
      simp only [ok_bind]
      obtain ⟨haccess, hshape⟩ := hsource (accesses.val[index.val]'hi) (List.getElem_mem hi)
      have hvlen : alloc.vec.Vec.len (accesses.val[index.val]'hi).values = alloc.vec.Vec.len chosen.values :=
        UScalar.eq_of_val_eq (by simpa [alloc.vec.Vec.len] using hshape.2.1)
      have hilength : alloc.vec.Vec.len (accesses.val[index.val]'hi).increments = alloc.vec.Vec.len chosen.values :=
        UScalar.eq_of_val_eq (by simpa [alloc.vec.Vec.len] using hshape.2.2)
      simp only [hvlen, hilength, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      apply WP.spec_bind (map_key_equal_spec (alloc.vec.Vec.deref chosen.key)
        (alloc.vec.Vec.deref (accesses.val[index.val]'hi).key) B
        (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hchosen)
        (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using haccess.1)
        (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hkcap))
      intro comparison hcomparison
      simp only [alloc.vec.Vec.deref, Slice.from_val] at hcomparison
      cases comparison with
      | None => exact False.elim (hcomparison hshape.1.symm)
      | Some equal =>
        have hinc : component.val < (accesses.val[index.val]'hi).increments.val.length := by
          have := hshape.2.2
          omega
        simp only [alloc.vec.Vec.index_slice_index]
        rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec (accesses.val[index.val]'hi).increments component hinc)]
        simp only [ok_bind, multiply_eq, add_expression_eq]
        apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
        intro next hnext
        have hn : next.val = index.val + 1 := by simpa using hnext
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
        · refine represents_congr _ _ _ (represents_add _ _ _ _ hcurrent
            (FeeExpression.represents_multiply _ _ _ _ hcomparison.2.1
              (expression_represents _ (haccess.2 _ (List.getElem_mem hinc))))) ?_
          intro env
          simp only [hn, nextComponentValue, Finset.sum_range_succ,
            selectedIncrement, List.getD_eq_getElem _ _ hi, expressionAt,
            List.getD_eq_getElem _ _ hinc]
          by_cases same : keyValues chosen.key.val env = keyValues (accesses.val[index.val]'hi).key.val env
          · simp only [same, ite_true, one_mul]
            ring
          · simp only [same, ite_false, zero_mul]
            ring
        · rw [hn, next_component_cost_succ]
          have hcomparisonCost := hcomparison.2.2
          simp only [expressionCost, List.getD_eq_getElem _ _ hi, expressionAt,
            List.getD_eq_getElem _ _ hinc]
          omega
    · rw [ite_eq_right hlt, spec_ok]
      have hend : index.val = accesses.val.length := by
        have : ¬index.val < accesses.val.length := by simpa [Slice.len] using hlt
        omega
      simpa only [hend] using And.intro hcurrent hcost
  · refine ⟨by simp, ?_, ?_⟩
    · refine ⟨by trivial, ?_⟩
      intro env
      simp only [absScalarExpr, SemArb.World.ScalarExpr.eval, nextComponentValue,
        List.getD_eq_getElem _ _ hcomponent]
      simp
    · simp [expressionCost, nextComponentCost]

def NextValuesResult (accesses : List policy_map.MapAccess) (chosen : policy_map.MapAccess)
    (B : Nat) (output : alloc.vec.Vec Expression) (count : Nat) : Prop :=
  output.val.length = count ∧ ∀ (component : Nat), component < count →
    Represents (expressionAt output.val component)
      (nextComponentValue accesses chosen component accesses.length) ∧
    expressionCost B (expressionAt output.val component) ≤
      nextComponentCost B accesses chosen component accesses.length

theorem map_next_values_spec (accesses : Slice policy_map.MapAccess) (selected : Std.Usize)
    (B : Nat) (hselected : selected.val < accesses.val.length)
    (hsource : ∀ access ∈ accesses.val,
      AccessRepresentation access ∧ AccessShape (accesses.val[selected.val]'hselected) access)
    (hcap : accesses.val.length < Usize.max)
    (hkcap : (accesses.val[selected.val]'hselected).key.val.length < Usize.max)
    (hvcap : (accesses.val[selected.val]'hselected).values.val.length < Usize.max) :
    policy_map.map_next_values accesses selected ⦃ result => match result with
      | .None => False
      | .Some output => NextValuesResult accesses.val (accesses.val[selected.val]'hselected) B output
          (accesses.val[selected.val]'hselected).values.val.length ⦄ := by
  unfold policy_map.map_next_values
  have hgood : ¬selected >= Slice.len accesses := by simpa [Slice.len] using not_le.mpr hselected
  rw [ite_eq_right hgood, eq_ok_of_spec_eq (Slice.index_usize_spec accesses selected hselected)]
  simp only [ok_bind]
  unfold policy_map.map_next_values_loop
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec Expression × Std.Usize =>
      (accesses.val[selected.val]'hselected).values.val.length - s.2.val)
    (inv := fun s => s.2.val ≤ (accesses.val[selected.val]'hselected).values.val.length ∧
      NextValuesResult accesses.val (accesses.val[selected.val]'hselected) B s.1 s.2.val)
  · rintro ⟨current, component⟩ ⟨hcle, hcurrent⟩
    dsimp only at *
    unfold policy_map.map_next_values_loop.body
    by_cases hlt : component < alloc.vec.Vec.len (accesses.val[selected.val]'hselected).values
    · rw [ite_eq_left hlt]
      have hc : component.val < (accesses.val[selected.val]'hselected).values.val.length := by
        simpa [alloc.vec.Vec.len] using hlt
      apply WP.spec_bind (next_component_spec accesses _ component B hc
        (hsource _ (List.getElem_mem hselected)).1.1 hsource hcap hkcap)
      intro result hresult
      cases result with
      | None => exact False.elim hresult
      | Some value =>
        apply WP.spec_bind (alloc.vec.Vec.push_spec current value (by have := hcurrent.1; omega))
        intro next hnext
        apply WP.spec_bind (Usize.add_spec (x := component) (y := 1#usize) (by simp; omega))
        intro component' hcomponent'
        have hv : component'.val = component.val + 1 := by simpa using hcomponent'
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
        · simp [hnext, hcurrent.1, hv]
        · intro index hi
          by_cases old : index < component.val
          · have hold : index < current.val.length := by have := hcurrent.1; omega
            have hnew : index < next.val.length := by simp [hnext]; omega
            have same : expressionAt next.val index = expressionAt current.val index := by
              unfold expressionAt
              rw [List.getD_eq_getElem _ _ hnew, List.getD_eq_getElem _ _ hold]
              simp only [hnext, List.getElem_append_left hold]
            simpa only [same] using hcurrent.2 index old
          · have last : index = component.val := by omega
            subst index
            have hnew : component.val < next.val.length := by simp [hnext, hcurrent.1]
            have same : expressionAt next.val component.val = value := by
              unfold expressionAt
              rw [List.getD_eq_getElem _ _ hnew]
              simp [hnext, ← hcurrent.1]
            simpa only [same] using hresult
    · rw [ite_eq_right hlt, spec_ok]
      have hend : component.val = (accesses.val[selected.val]'hselected).values.val.length := by
        have : ¬component.val < (accesses.val[selected.val]'hselected).values.val.length := by
          simpa [alloc.vec.Vec.len] using hlt
        omega
      simpa only [hend] using hcurrent
  · simp [NextValuesResult]

theorem next_values_wf (accesses : List policy_map.MapAccess) (chosen : policy_map.MapAccess)
    (B : Nat) (output : alloc.vec.Vec Expression) (count : Nat)
    (result : NextValuesResult accesses chosen B output count) : InputsWF output.val := by
  intro expression hmember
  obtain ⟨index, hi, same⟩ := List.mem_iff_getElem.mp hmember
  subst expression
  have hwf := (result.2 index (by have := result.1; omega)).1.choose
  simpa only [expressionAt, List.getD_eq_getElem _ _ hi] using hwf

def NewKeyPrefix (accesses : List policy_map.MapAccess) (chosen : policy_map.MapAccess)
    (count : Nat) (env : Std.Usize → ℚ) : Prop :=
  ∀ index, index < count → keyValues chosen.key.val env ≠ keyValues (accesses.getD index chosen).key.val env

theorem new_key_prefix_succ (accesses : List policy_map.MapAccess) (chosen : policy_map.MapAccess)
    (count : Nat) (env : Std.Usize → ℚ) :
    NewKeyPrefix accesses chosen (count + 1) env ↔ NewKeyPrefix accesses chosen count env ∧
      keyValues chosen.key.val env ≠ keyValues (accesses.getD count chosen).key.val env := by
  constructor
  · intro h
    exact ⟨fun index hi => h index (by omega), h count (by omega)⟩
  · rintro ⟨h, last⟩ index hi
    by_cases same : index = count
    · simpa only [same] using last
    · exact h index (by omega)

def firstKeyCost (B : Nat) (accesses : List policy_map.MapAccess) (chosen : policy_map.MapAccess)
    (count : Nat) : Nat :=
  2 + ∑ index ∈ Finset.range count,
    (keyComparisonCost B chosen.key.val (accesses.getD index chosen).key.val chosen.key.val.length + 5)

theorem first_key_cost_succ (B : Nat) (accesses : List policy_map.MapAccess)
    (chosen : policy_map.MapAccess) (count : Nat) :
    firstKeyCost B accesses chosen (count + 1) = firstKeyCost B accesses chosen count +
      keyComparisonCost B chosen.key.val (accesses.getD count chosen).key.val chosen.key.val.length + 5 := by
  simp only [firstKeyCost, Finset.sum_range_succ]
  omega

theorem indicator_difference (P : Prop) :
    (1 : ℚ) - (if P then 1 else 0) = if ¬P then 1 else 0 := by
  by_cases hp : P <;> simp [hp]

/-- Exactly the first occurrence of each evaluated native key contributes to the
aggregate. Syntactically different expressions with the same value still count once. -/
theorem first_key_spec (accesses : Slice policy_map.MapAccess) (selected : Std.Usize)
    (B : Nat) (hselected : selected.val < accesses.val.length)
    (hsource : ∀ access ∈ accesses.val, InputsWF access.key.val ∧
      access.key.val.length = (accesses.val[selected.val]'hselected).key.val.length)
    (hcap : accesses.val.length < Usize.max)
    (hkcap : (accesses.val[selected.val]'hselected).key.val.length < Usize.max) :
    policy_map.first_key accesses selected ⦃ result => match result with
      | .None => False
      | .Some output => Represents output (fun env =>
          if NewKeyPrefix accesses.val (accesses.val[selected.val]'hselected) selected.val env then 1 else 0) ∧
        expressionCost B output ≤ firstKeyCost B accesses.val (accesses.val[selected.val]'hselected) selected.val ⦄ := by
  unfold policy_map.first_key
  have hgood : ¬selected >= Slice.len accesses := by simpa [Slice.len] using not_le.mpr hselected
  rw [ite_eq_right hgood]
  apply WP.spec_bind q_one_spec
  rintro one ⟨hone, howf, hos⟩
  simp only [constant_expression_eq, ok_bind]
  unfold policy_map.first_key_loop
  apply loop.spec_decr_nat
    (measure := fun s : Expression × Std.Usize => selected.val - s.2.val)
    (inv := fun s => s.2.val ≤ selected.val ∧ Represents s.1 (fun env =>
        if NewKeyPrefix accesses.val (accesses.val[selected.val]'hselected) s.2.val env then 1 else 0) ∧
      expressionCost B s.1 ≤ firstKeyCost B accesses.val (accesses.val[selected.val]'hselected) s.2.val)
  · rintro ⟨current, earlier⟩ ⟨hele, hcurrent, hcost⟩
    dsimp only at *
    unfold policy_map.first_key_loop.body
    by_cases hlt : earlier < selected
    · rw [ite_eq_left hlt]
      have hel : earlier.val < selected.val := hlt
      have he : earlier.val < accesses.val.length := by have : earlier.val < selected.val := hlt; omega
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec accesses selected hselected)]
      simp only [ok_bind]
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec accesses earlier he)]
      simp only [ok_bind]
      apply WP.spec_bind (map_key_equal_spec
        (alloc.vec.Vec.deref (accesses.val[selected.val]'hselected).key)
        (alloc.vec.Vec.deref (accesses.val[earlier.val]'he).key) B
        (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using (hsource _ (List.getElem_mem hselected)).1)
        (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using (hsource _ (List.getElem_mem he)).1)
        (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hkcap))
      intro comparison hcomparison
      simp only [alloc.vec.Vec.deref, Slice.from_val] at hcomparison
      cases comparison with
      | None => exact False.elim (hcomparison (hsource _ (List.getElem_mem he)).2.symm)
      | Some equal =>
        simp only [constant_expression_eq, ok_bind, subtract_expression_eq, multiply_eq]
        apply WP.spec_bind (Usize.add_spec (x := earlier) (y := 1#usize) (by simp; omega))
        intro next hnext
        have hn : next.val = earlier.val + 1 := by simpa using hnext
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
        · refine represents_congr _ _ _ (FeeExpression.represents_multiply _ _ _ _ hcurrent
            (represents_subtract _ _ _ _ (FeeExpression.represents_constant one howf) hcomparison.2.1)) ?_
          intro env
          simp only [hone, hn,
            new_key_prefix_succ, List.getD_eq_getElem _ _ he]
          by_cases first : NewKeyPrefix accesses.val (accesses.val[selected.val]'hselected) earlier.val env <;>
            by_cases same : keyValues (accesses.val[selected.val]'hselected).key.val env =
              keyValues (accesses.val[earlier.val]'he).key.val env <;> simp [first, same]
        · rw [hn, first_key_cost_succ]
          have hcomparisonCost := hcomparison.2.2
          simp only [expressionCost, List.getD_eq_getElem _ _ he]
          omega
    · rw [ite_eq_right hlt, spec_ok]
      have hend : earlier.val = selected.val := by have : ¬earlier.val < selected.val := hlt; omega
      simpa only [hend] using And.intro hcurrent hcost
  · refine ⟨by simp, ?_, ?_⟩
    · refine represents_congr _ _ _ (FeeExpression.represents_constant one howf) ?_
      intro env
      simp [hone, NewKeyPrefix]
    · simp only [expressionCost, firstKeyCost]
      omega

theorem sum_take_getD {T : Type} (values : List T) (fallback : T) (value : T → ℚ)
    (count : Nat) (hcount : count ≤ values.length) :
    ((values.take count).map value).sum =
      ∑ index ∈ Finset.range count, value (values.getD index fallback) := by
  induction count with
  | zero => simp
  | succ count ih =>
    have hi : count < values.length := by omega
    rw [List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton, ih (by omega), Finset.sum_range_succ,
      List.getD_eq_getElem _ _ hi]

noncomputable def nativeUpdates (accesses : List policy_map.MapAccess) (env : Std.Usize → ℚ) :
    List (SemArb.World.PolicyMap.Update (List ℚ) Nat) :=
  accesses.map fun access => (keyValues access.key.val env,
    fun component => expressionValue (expressionAt access.increments.val component) env)

def LookupCorrespondence (original : SemArb.World.PolicyMap.State (List ℚ) Nat)
    (accesses : List policy_map.MapAccess) (env : Std.Usize → ℚ) : Prop :=
  ∀ access ∈ accesses, ∀ component, component < access.values.val.length →
    env (access.values.val.getD component 0#usize) = original (keyValues access.key.val env) component

theorem selected_increment_sum (accesses : List policy_map.MapAccess)
    (chosen : policy_map.MapAccess) (component : Nat) (env : Std.Usize → ℚ) :
    (∑ index ∈ Finset.range accesses.length, selectedIncrement accesses chosen component index env) =
      SemArb.World.PolicyMap.increment (nativeUpdates accesses env) (keyValues chosen.key.val env) component := by
  have hsum := sum_take_getD accesses chosen (fun access =>
    if keyValues chosen.key.val env = keyValues access.key.val env then
      expressionValue (expressionAt access.increments.val component) env else 0) accesses.length le_rfl
  simpa [List.take_length, selectedIncrement, nativeUpdates,
    SemArb.World.PolicyMap.increment, List.map_map, Function.comp_def, eq_comm] using hsum.symm

/-- The syntax constructor is connected to the actual native map, including its source
default for absent keys. Only genuine lookup correspondence supplies an old cell value. -/
theorem next_component_value_eq_native (original : SemArb.World.PolicyMap.State (List ℚ) Nat)
    (accesses : List policy_map.MapAccess) (chosen : policy_map.MapAccess) (component : Nat)
    (env : Std.Usize → ℚ) (hchosen : chosen ∈ accesses)
    (hcomponent : component < chosen.values.val.length)
    (hlookup : LookupCorrespondence original accesses env) :
    nextComponentValue accesses chosen component accesses.length env =
      SemArb.World.PolicyMap.next original (nativeUpdates accesses env) (keyValues chosen.key.val env) component := by
  rw [nextComponentValue, hlookup chosen hchosen component hcomponent, selected_increment_sum]
  rfl

theorem next_values_native (original : SemArb.World.PolicyMap.State (List ℚ) Nat)
    (accesses : List policy_map.MapAccess) (chosen : policy_map.MapAccess) (B : Nat)
    (output : alloc.vec.Vec Expression)
    (result : NextValuesResult accesses chosen B output chosen.values.val.length)
    (hchosen : chosen ∈ accesses) (component : Nat) (hcomponent : component < chosen.values.val.length)
    (env : Std.Usize → ℚ) (hlookup : LookupCorrespondence original accesses env) :
    expressionValue (expressionAt output.val component) env =
      SemArb.World.PolicyMap.next original (nativeUpdates accesses env) (keyValues chosen.key.val env) component := by
  obtain ⟨hwf, hvalue⟩ := (result.2 component hcomponent).1
  simp only [expressionValue, dite_eq_left hwf, hvalue env]
  exact next_component_value_eq_native original accesses chosen component env hchosen hcomponent hlookup

def EqualityForms (state : List Std.Usize) (expression : Expression) (B : Nat)
    (positive negative : policy_invariant.StateConstraint) : Prop :=
  FormRep state (expressionValue expression) (formLimbCap expression) positive ∧
  expressionCost B positive.remainder ≤ remainderCost B expression ∧
  FormRep state (fun env => -expressionValue expression env) (formLimbCap expression + 1) negative ∧
  expressionCost B negative.remainder ≤ remainderCost B expression + 3

def AppendEqualityResult (state : List Std.Usize) (expression : Expression) (B : Nat)
    (before after : alloc.vec.Vec policy_invariant.StateConstraint) : Prop :=
  ∃ positive negative, after.val = before.val ++ [positive, negative] ∧
    EqualityForms state expression B positive negative

/-- Equality contributes both exact inequality signs to the same claim list. The prior
claims are preserved, and both normalized forms retain their original expression meaning. -/
theorem append_equality_spec (state : Slice Std.Usize)
    (target : alloc.vec.Vec policy_invariant.StateConstraint) (expression : Expression) (B : Nat)
    (he : ScalarExprWF expression) (hlen : state.val.length < Usize.max)
    (htarget : target.val.length + 2 < Usize.max)
    (hcap : 2 * (formLimbCap expression + 2) + 4 < Usize.max) :
    policy_map.append_equality state target expression ⦃ output =>
      AppendEqualityResult state.val expression B target output ⦄ := by
  unfold policy_map.append_equality
  apply WP.spec_bind (state_form_storage_spec state expression B he hlen (by omega))
  rintro positive ⟨hpositive, hpositiveCost⟩
  apply WP.spec_bind (alloc.vec.Vec.push_spec target positive (by omega))
  intro next hnext
  apply WP.spec_bind (state_form_storage_spec state (.Neg expression) B he hlen
    (by simpa only [formLimbCap] using hcap))
  rintro negative ⟨hnegative, hnegativeCost⟩
  refine spec_mono (alloc.vec.Vec.push_spec next negative (by
    simp only [hnext, List.length_append, List.length_singleton]
    omega)) ?_
  intro output houtput
  refine ⟨positive, negative, ?_, hpositive, hpositiveCost, ?_, ?_⟩
  · simp only [houtput, hnext, List.append_assoc, List.singleton_append]
  · refine formRep_congr _ _ _ _ _ hnegative ?_
    intro env
    simp only [expressionValue, ScalarExprWF, dite_eq_left he, absScalarExpr,
      SemArb.World.ScalarExpr.eval]
  · simpa only [remainderCost] using hnegativeCost

theorem equality_forms_iff (state : List Std.Usize) (expression : Expression) (B : Nat)
    (positive negative : policy_invariant.StateConstraint)
    (forms : EqualityForms state expression B positive negative) (env : Std.Usize → ℚ) :
    (0 ≤ constraintValue state positive env ∧ 0 ≤ constraintValue state negative env) ↔
      expressionValue expression env = 0 := by
  rw [forms.1.2.2 env, forms.2.2.1.2.2 env]
  constructor
  · rintro ⟨hpositive, hnegative⟩
    linarith
  · intro zero
    simp [zero]

end SemArb.Realization.PolicyMapSubstitution
