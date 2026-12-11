import SemArb.Realization.PolicyMapPremises

/-! Repeated native keys read one original map value. The executable alias conditions are
equalities implied by that lookup correspondence, with both signs retained. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace SemArb.Realization.PolicyMapAlias

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.PolicyOperator
open SemArb.Realization.PolicyInvariant SemArb.Realization.PolicySubstitution
open SemArb.Realization.PolicyMapSubstitution SemArb.Realization.PolicyMapCoordinates
open SemArb.Realization.PolicyMapPremises
open scoped BigOperators

def AliasedLookups (accesses : List policy_map.MapAccess) (env : Std.Usize → ℚ) : Prop :=
  ∀ current ∈ accesses, ∀ previous ∈ accesses,
    keyValues current.key.val env = keyValues previous.key.val env →
    ∀ (component : Nat), component < current.values.val.length → component < previous.values.val.length →
      env (current.values.val.getD component 0#usize) = env (previous.values.val.getD component 0#usize)

theorem lookup_correspondence_aliases (accesses : List policy_map.MapAccess)
    (original : SemArb.World.PolicyMap.State (List ℚ) Nat) (env : Std.Usize → ℚ)
    (hlookup : LookupCorrespondence original accesses env) : AliasedLookups accesses env := by
  intro current hcurrent previous hprevious same component hc hp
  rw [hlookup current hcurrent component hc, hlookup previous hprevious component hp, same]

def ZeroExpressionsFor (environments : (Std.Usize → ℚ) → Prop) (expressions : List Expression) : Prop :=
  InputsWF expressions ∧ ∀ env, environments env →
    ∀ expression ∈ expressions, expressionValue expression env = 0

theorem zero_expressions_append (environments : (Std.Usize → ℚ) → Prop) (left right : List Expression)
    (hl : ZeroExpressionsFor environments left) (hr : ZeroExpressionsFor environments right) :
    ZeroExpressionsFor environments (left ++ right) := by
  constructor
  · intro expression hmem
    rcases List.mem_append.mp hmem with hm | hm
    · exact hl.1 expression hm
    · exact hr.1 expression hm
  · intro env henv expression hmem
    rcases List.mem_append.mp hmem with hm | hm
    · exact hl.2 env henv expression hm
    · exact hr.2 env henv expression hm

theorem input_represents (coordinate : Std.Usize) : Represents (.Input coordinate) (fun env => env coordinate) :=
  ⟨trivial, fun _ => rfl⟩

theorem negation_value (expression : Expression) (hwf : ScalarExprWF expression) (env : Std.Usize → ℚ) :
    expressionValue (.Neg expression) env = -expressionValue expression env := by
  simp [expressionValue, ScalarExprWF, hwf, absScalarExpr, SemArb.World.ScalarExpr.eval]

theorem alias_components_spec (environments : (Std.Usize → ℚ) → Prop)
    (original : alloc.vec.Vec Expression) (current previous : alloc.vec.Vec Std.Usize)
    (same : Expression) (hsame : ScalarExprWF same)
    (hshape : current.val.length = previous.val.length)
    (hcapacity : original.val.length + 2 * current.val.length < Usize.max)
    (hsource : ZeroExpressionsFor environments original.val)
    (hzero : ∀ env, environments env → ∀ component, component < current.val.length →
      expressionValue same env * (env (current.val.getD component 0#usize) -
        env (previous.val.getD component 0#usize)) = 0) :
    policy_map.previous_alias_constraints_loop0_loop0 original current previous same 0#usize
      ⦃ result => result.val.length = original.val.length + 2 * current.val.length ∧
        ZeroExpressionsFor environments result.val ⦄ := by
  unfold policy_map.previous_alias_constraints_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec Expression × Std.Usize => current.val.length - s.2.val)
    (inv := fun s : alloc.vec.Vec Expression × Std.Usize => s.2.val ≤ current.val.length ∧
      s.1.val.length = original.val.length + 2 * s.2.val ∧ ZeroExpressionsFor environments s.1.val)
  · rintro ⟨output, component⟩ ⟨hile, hlength, hbefore⟩
    dsimp only at *
    unfold policy_map.previous_alias_constraints_loop0_loop0.body
    by_cases hlt : component < alloc.vec.Vec.len current
    · rw [ite_eq_left hlt]
      have hi : component.val < current.val.length := by simpa [alloc.vec.Vec.len] using hlt
      have hp : component.val < previous.val.length := by omega
      rw [alloc.vec.Vec.index_slice_index,
        eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec current component hi), ok_bind, input_eq, ok_bind,
        alloc.vec.Vec.index_slice_index,
        eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec previous component hp), ok_bind, input_eq, ok_bind]
      simp only [subtract_expression_eq, multiply_eq, expression_clone_eq, ok_bind]
      let equality : Expression := .Mul same
        (.Add (.Input (current.val[component.val]'hi)) (.Neg (.Input (previous.val[component.val]'hp))))
      have hterm : Represents equality (fun env => expressionValue same env *
          (env (current.val[component.val]'hi) - env (previous.val[component.val]'hp))) :=
        FeeExpression.represents_multiply _ _ _ _ (expression_represents same hsame)
          (represents_subtract _ _ _ _ (input_represents _) (input_represents _))
      apply WP.spec_bind (alloc.vec.Vec.push_spec output equality (by omega))
      intro first hfirst
      apply WP.spec_bind (alloc.vec.Vec.push_spec first (.Neg equality) (by
        simp only [hfirst, List.length_append, List.length_cons, List.length_nil]
        omega))
      intro next hnext
      apply WP.spec_bind (Usize.add_spec (x := component) (y := 1#usize) (by simp; omega))
      intro component1 hcomponent1
      have hv : component1.val = component.val + 1 := by simpa using hcomponent1
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
      · simp only [hnext, hfirst, List.length_append, List.length_cons, List.length_nil, hlength, hv]
        omega
      · have heq : ZeroExpressionsFor environments [equality] := by
          refine ⟨by simpa [InputsWF, ScalarExprWF] using hterm.1, ?_⟩
          intro env henv expression hmem
          have he : expression = equality := by simpa using hmem
          subst expression
          rw [represents_value equality _ hterm env]
          simpa only [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hp]
            using hzero env henv component.val hi
        have hneg : ZeroExpressionsFor environments [.Neg equality] := by
          refine ⟨by simpa [InputsWF, ScalarExprWF] using hterm.1, ?_⟩
          intro env henv expression hmem
          have he : expression = .Neg equality := by simpa using hmem
          subst expression
          rw [negation_value equality hterm.1 env, heq.2 env henv equality (by simp), neg_zero]
        rw [hnext, hfirst]
        exact zero_expressions_append environments _ _
          (zero_expressions_append environments _ _ hbefore heq) hneg
    · rw [ite_eq_right hlt, spec_ok]
      have hend : component.val = current.val.length := by
        have : ¬component.val < current.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      exact ⟨by simpa only [hend] using hlength, hbefore⟩
  · exact ⟨by simp, by simp, hsource⟩

theorem previous_alias_constraints_spec (accesses : Slice policy_map.MapAccess) (index : Std.Usize)
    (hi : index.val < accesses.val.length)
    (hkeys : ∀ access ∈ accesses.val, InputsWF access.key.val)
    (hkeylen : (accesses.val[index.val]'hi).key.val.length < Usize.max)
    (hindex : index.val < Usize.max)
    (hcapacity : 2 * index.val * (accesses.val[index.val]'hi).values.val.length < Usize.max) :
    policy_map.previous_alias_constraints accesses index ⦃ result => match result with
      | .None => True
      | .Some output => output.val.length = 2 * index.val * (accesses.val[index.val]'hi).values.val.length ∧
          ZeroExpressionsFor (AliasedLookups accesses.val) output.val ⦄ := by
  unfold policy_map.previous_alias_constraints
  have hinside : ¬index >= Slice.len accesses := by simpa [Slice.len] using not_le.mpr hi
  rw [ite_eq_right hinside, eq_ok_of_spec_eq (Slice.index_usize_spec accesses index hi), ok_bind]
  unfold policy_map.previous_alias_constraints_loop0
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec Expression × Std.Usize => index.val - s.2.val)
    (inv := fun s : alloc.vec.Vec Expression × Std.Usize => s.2.val ≤ index.val ∧
      s.1.val.length = 2 * s.2.val * (accesses.val[index.val]'hi).values.val.length ∧
      ZeroExpressionsFor (AliasedLookups accesses.val) s.1.val)
  · rintro ⟨output, earlier⟩ ⟨hile, hlength, hbefore⟩
    dsimp only at *
    unfold policy_map.previous_alias_constraints_loop0.body
    by_cases hlt : earlier < index
    · rw [ite_eq_left hlt]
      have he : earlier.val < accesses.val.length := by have : earlier.val < index.val := hlt; omega
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec accesses earlier he), ok_bind]
      by_cases hbad : alloc.vec.Vec.len (accesses.val[index.val]'hi).values !=
          alloc.vec.Vec.len (accesses.val[earlier.val]'he).values
      · simp [hbad]
      · rw [ite_eq_right hbad]
        have hshape : (accesses.val[index.val]'hi).values.val.length =
            (accesses.val[earlier.val]'he).values.val.length := by simpa [alloc.vec.Vec.len] using hbad
        apply WP.spec_bind (map_key_equal_spec (alloc.vec.Vec.deref (accesses.val[index.val]'hi).key)
          (alloc.vec.Vec.deref (accesses.val[earlier.val]'he).key) 0
          (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hkeys _ (List.getElem_mem hi))
          (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hkeys _ (List.getElem_mem he))
          (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hkeylen))
        intro keyResult hkeyResult
        cases keyResult with
        | None => simp
        | Some same =>
          have hsame := hkeyResult.2.1
          apply WP.spec_bind (alias_components_spec (AliasedLookups accesses.val) output
            (accesses.val[index.val]'hi).values (accesses.val[earlier.val]'he).values same hsame.1 hshape
            (by have hearlier : earlier.val < index.val := hlt; nlinarith)
            hbefore (by
              intro env henv component hc
              have hp : component < (accesses.val[earlier.val]'he).values.val.length := by omega
              rw [represents_value same _ hsame env]
              simp only [alloc.vec.Vec.deref, Slice.from_val]
              by_cases sameKey : keyValues (accesses.val[index.val]'hi).key.val env =
                  keyValues (accesses.val[earlier.val]'he).key.val env
              · rw [ite_eq_left sameKey,
                  henv _ (List.getElem_mem hi) _ (List.getElem_mem he) sameKey component hc hp,
                  sub_self, mul_zero]
              · rw [ite_eq_right sameKey, zero_mul]))
          intro next hnext
          apply WP.spec_bind (Usize.add_spec (x := earlier) (y := 1#usize) (by
            have hearlier : earlier.val < index.val := hlt
            simp; omega))
          intro earlier1 hearlier1
          have hv : earlier1.val = earlier.val + 1 := by simpa using hearlier1
          rw [spec_ok]
          dsimp only
          refine ⟨⟨by have hearlier : earlier.val < index.val := hlt; omega, ?_, hnext.2⟩, ?_⟩
          · rw [hnext.1, hlength, hv]
            ring
          · have hearlier : earlier.val < index.val := hlt
            omega
    · rw [ite_eq_right hlt, spec_ok]
      have hend : earlier.val = index.val := by have : ¬earlier.val < index.val := hlt; omega
      exact ⟨by simpa only [hend] using hlength, hbefore⟩
  · simp [ZeroExpressionsFor, InputsWF]

theorem alias_append_spec (original added : alloc.vec.Vec Expression)
    (hcapacity : original.val.length + added.val.length < Usize.max) :
    policy_map.map_alias_constraints_loop0_loop0 original added 0#usize
      ⦃ result => result.val = original.val ++ added.val ⦄ := by
  unfold policy_map.map_alias_constraints_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec Expression × Std.Usize => added.val.length - s.2.val)
    (inv := fun s : alloc.vec.Vec Expression × Std.Usize => s.2.val ≤ added.val.length ∧
      s.1.val = original.val ++ added.val.take s.2.val)
  · rintro ⟨output, part⟩ ⟨hile, hbefore⟩
    dsimp only at *
    unfold policy_map.map_alias_constraints_loop0_loop0.body
    by_cases hlt : part < alloc.vec.Vec.len added
    · rw [ite_eq_left hlt]
      have hi : part.val < added.val.length := by simpa [alloc.vec.Vec.len] using hlt
      rw [alloc.vec.Vec.index_slice_index,
        eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec added part hi), ok_bind, expression_clone_eq, ok_bind]
      apply WP.spec_bind (alloc.vec.Vec.push_spec output (added.val[part.val]'hi) (by
        simp only [hbefore, List.length_append, List.length_take]
        omega))
      intro next hnext
      apply WP.spec_bind (Usize.add_spec (x := part) (y := 1#usize) (by simp; omega))
      intro part1 hpart1
      have hv : part1.val = part.val + 1 := by simpa using hpart1
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [hnext, hbefore, hv, List.take_succ_eq_append_getElem hi, List.append_assoc]
    · rw [ite_eq_right hlt, spec_ok]
      have hend : part.val = added.val.length := by
        have : ¬part.val < added.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      simpa only [hend, List.take_length] using hbefore
  · simp

def aliasCount (accesses : List policy_map.MapAccess) (count : Nat) : Nat :=
  ∑ index ∈ Finset.range count,
    2 * index * ((accesses.map fun access => access.values.val.length).getD index 0)

theorem alias_count_succ (accesses : List policy_map.MapAccess) (index : Nat) (hi : index < accesses.length) :
    aliasCount accesses (index + 1) =
      aliasCount accesses index + 2 * index * (accesses[index]'hi).values.val.length := by
  have hmap : index < (accesses.map fun access => access.values.val.length).length := by
    simpa only [List.length_map] using hi
  simp only [aliasCount, Finset.sum_range_succ]
  rw [List.getD_eq_getElem (accesses.map fun access => access.values.val.length) 0 hmap,
    List.getElem_map]

theorem alias_count_mono (accesses : List policy_map.MapAccess) (m n : Nat) (hmn : m ≤ n) :
    aliasCount accesses m ≤ aliasCount accesses n := by
  unfold aliasCount
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn)
  intros
  exact Nat.zero_le _

/-- Every repeated-key equality is constructed from the original lookup coordinates.
Their full list is true under one actual map; they impose no extra source-world condition. -/
theorem map_alias_constraints_spec (accesses : Slice policy_map.MapAccess)
    (hkeys : ∀ access ∈ accesses.val, InputsWF access.key.val)
    (hkeylength : ∀ access ∈ accesses.val, access.key.val.length < Usize.max)
    (hlen : accesses.val.length < Usize.max)
    (hcapacity : aliasCount accesses.val accesses.val.length < Usize.max) :
    policy_map.map_alias_constraints accesses ⦃ result => match result with
      | .None => True
      | .Some output => output.val.length = aliasCount accesses.val accesses.val.length ∧
          ZeroExpressionsFor (AliasedLookups accesses.val) output.val ⦄ := by
  unfold policy_map.map_alias_constraints policy_map.map_alias_constraints_loop0
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec Expression × Std.Usize => accesses.val.length - s.2.val)
    (inv := fun s : alloc.vec.Vec Expression × Std.Usize => s.2.val ≤ accesses.val.length ∧
      s.1.val.length = aliasCount accesses.val s.2.val ∧
      ZeroExpressionsFor (AliasedLookups accesses.val) s.1.val)
  · rintro ⟨output, index⟩ ⟨hile, hlength, hbefore⟩
    dsimp only at *
    unfold policy_map.map_alias_constraints_loop0.body
    by_cases hlt : index < Slice.len accesses
    · rw [ite_eq_left hlt]
      have hi : index.val < accesses.val.length := by simpa [Slice.len] using hlt
      have hprefix := alias_count_mono accesses.val (index.val + 1) accesses.val.length (by omega)
      rw [alias_count_succ accesses.val index.val hi] at hprefix
      apply WP.spec_bind (previous_alias_constraints_spec accesses index hi hkeys
        (hkeylength _ (List.getElem_mem hi)) (by omega) (by omega))
      intro previousResult hprevious
      cases previousResult with
      | None => simp
      | Some previous =>
        apply WP.spec_bind (alias_append_spec output previous (by rw [hlength, hprevious.1]; omega))
        intro next hnext
        apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
        intro index1 hindex1
        have hv : index1.val = index.val + 1 := by simpa using hindex1
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
        · rw [hnext, List.length_append, hlength, hprevious.1, hv,
            alias_count_succ accesses.val index.val hi]
        · rw [hnext]
          exact zero_expressions_append _ _ _ hbefore hprevious.2
    · rw [ite_eq_right hlt, spec_ok]
      have hend : index.val = accesses.val.length := by
        have : ¬index.val < accesses.val.length := by simpa [Slice.len] using hlt
        omega
      exact ⟨by simpa only [hend] using hlength, hbefore⟩
  · simp [aliasCount, ZeroExpressionsFor, InputsWF]

end SemArb.Realization.PolicyMapAlias
