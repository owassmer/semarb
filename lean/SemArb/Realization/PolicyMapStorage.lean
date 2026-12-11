import SemArb.Realization.PolicyMapLookup

/-! Storage for lookup facts follows the retained key expressions and invariant syntax.
These are representation bounds, with no restriction on the values of native map cells. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000

namespace SemArb.Realization.PolicyMapStorage

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.PolicyOperator
open SemArb.Realization.PolicyInvariant SemArb.Realization.PolicySubstitution
open SemArb.Realization.PolicyMapCoordinates SemArb.Realization.PolicyMapSubstitution
open SemArb.Realization.PolicyMapSuccessor SemArb.Realization.PolicyMapClaims
open SemArb.Realization.PolicyMapPremises SemArb.Realization.PolicyMapAlias
open SemArb.Realization.PolicyMapLookup

def ExpressionCosts (B C : Nat) (expressions : List Expression) : Prop :=
  ∀ expression ∈ expressions, expressionCost B expression ≤ C

theorem expression_costs_append (B C : Nat) (left right : List Expression)
    (hl : ExpressionCosts B C left) (hr : ExpressionCosts B C right) :
    ExpressionCosts B C (left ++ right) := by
  intro expression hmem
  rcases List.mem_append.mp hmem with hm | hm
  · exact hl expression hm
  · exact hr expression hm

theorem alias_components_cost_spec (original : alloc.vec.Vec Expression)
    (current previous : alloc.vec.Vec Std.Usize) (same : Expression) (B C : Nat)
    (hshape : current.val.length = previous.val.length)
    (hcapacity : original.val.length + 2 * current.val.length < Usize.max)
    (hsource : ExpressionCosts B C original.val)
    (hcost : expressionCost B same + 2 * B + 6 ≤ C) :
    policy_map.previous_alias_constraints_loop0_loop0 original current previous same 0#usize
      ⦃ result => result.val.length = original.val.length + 2 * current.val.length ∧
        ExpressionCosts B C result.val ⦄ := by
  unfold policy_map.previous_alias_constraints_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec Expression × Std.Usize => current.val.length - s.2.val)
    (inv := fun s : alloc.vec.Vec Expression × Std.Usize => s.2.val ≤ current.val.length ∧
      s.1.val.length = original.val.length + 2 * s.2.val ∧ ExpressionCosts B C s.1.val)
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
      · rw [hnext, hfirst]
        apply expression_costs_append B C _ _ (expression_costs_append B C _ _ hbefore ?_) ?_
        · intro expression hmem
          have he : expression = equality := by simpa using hmem
          subst expression
          simp only [equality, expressionCost]
          omega
        · intro expression hmem
          have he : expression = .Neg equality := by simpa using hmem
          subst expression
          simp only [equality, expressionCost]
          omega
    · rw [ite_eq_right hlt, spec_ok]
      have hend : component.val = current.val.length := by
        have : ¬component.val < current.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      exact ⟨by simpa only [hend] using hlength, hbefore⟩
  · exact ⟨by simp, by simp, hsource⟩

def AliasSourceCost (B C : Nat) (accesses : List policy_map.MapAccess) : Prop :=
  ∀ current ∈ accesses, ∀ previous ∈ accesses,
    keyComparisonCost B current.key.val previous.key.val current.key.val.length + 2 * B + 6 ≤ C

theorem previous_alias_cost_spec (accesses : Slice policy_map.MapAccess) (index : Std.Usize)
    (hi : index.val < accesses.val.length) (B C : Nat)
    (hkeys : ∀ access ∈ accesses.val, InputsWF access.key.val)
    (hkeylen : (accesses.val[index.val]'hi).key.val.length < Usize.max)
    (hindex : index.val < Usize.max)
    (hcapacity : 2 * index.val * (accesses.val[index.val]'hi).values.val.length < Usize.max)
    (hcost : AliasSourceCost B C accesses.val) :
    policy_map.previous_alias_constraints accesses index ⦃ result => match result with
      | .None => True
      | .Some output => output.val.length = 2 * index.val * (accesses.val[index.val]'hi).values.val.length ∧
          ExpressionCosts B C output.val ⦄ := by
  unfold policy_map.previous_alias_constraints
  have hinside : ¬index >= Slice.len accesses := by simpa [Slice.len] using not_le.mpr hi
  rw [ite_eq_right hinside, eq_ok_of_spec_eq (Slice.index_usize_spec accesses index hi), ok_bind]
  unfold policy_map.previous_alias_constraints_loop0
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec Expression × Std.Usize => index.val - s.2.val)
    (inv := fun s : alloc.vec.Vec Expression × Std.Usize => s.2.val ≤ index.val ∧
      s.1.val.length = 2 * s.2.val * (accesses.val[index.val]'hi).values.val.length ∧ ExpressionCosts B C s.1.val)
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
          (alloc.vec.Vec.deref (accesses.val[earlier.val]'he).key) B
          (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hkeys _ (List.getElem_mem hi))
          (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hkeys _ (List.getElem_mem he))
          (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hkeylen))
        intro keyResult hkeyResult
        cases keyResult with
        | None => simp
        | Some same =>
          apply WP.spec_bind (alias_components_cost_spec output
            (accesses.val[index.val]'hi).values (accesses.val[earlier.val]'he).values same B C hshape
            (by have hearlier : earlier.val < index.val := hlt; nlinarith) hbefore (by
              have hc := hcost _ (List.getElem_mem hi) _ (List.getElem_mem he)
              have hk := hkeyResult.2.2
              simp only [alloc.vec.Vec.deref, Slice.from_val] at hk
              omega))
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
  · simp [ExpressionCosts]

theorem map_alias_cost_spec (accesses : Slice policy_map.MapAccess) (B C : Nat)
    (hkeys : ∀ access ∈ accesses.val, InputsWF access.key.val)
    (hkeylength : ∀ access ∈ accesses.val, access.key.val.length < Usize.max)
    (hlen : accesses.val.length < Usize.max)
    (hcapacity : aliasCount accesses.val accesses.val.length < Usize.max)
    (hcost : AliasSourceCost B C accesses.val) :
    policy_map.map_alias_constraints accesses ⦃ result => match result with
      | .None => True
      | .Some output => output.val.length = aliasCount accesses.val accesses.val.length ∧
          ExpressionCosts B C output.val ⦄ := by
  unfold policy_map.map_alias_constraints policy_map.map_alias_constraints_loop0
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec Expression × Std.Usize => accesses.val.length - s.2.val)
    (inv := fun s : alloc.vec.Vec Expression × Std.Usize => s.2.val ≤ accesses.val.length ∧
      s.1.val.length = aliasCount accesses.val s.2.val ∧ ExpressionCosts B C s.1.val)
  · rintro ⟨output, index⟩ ⟨hile, hlength, hbefore⟩
    dsimp only at *
    unfold policy_map.map_alias_constraints_loop0.body
    by_cases hlt : index < Slice.len accesses
    · rw [ite_eq_left hlt]
      have hi : index.val < accesses.val.length := by simpa [Slice.len] using hlt
      have hprefix := alias_count_mono accesses.val (index.val + 1) accesses.val.length (by omega)
      rw [alias_count_succ accesses.val index.val hi] at hprefix
      apply WP.spec_bind (previous_alias_cost_spec accesses index hi B C hkeys
        (hkeylength _ (List.getElem_mem hi)) (by omega) (by omega) hcost)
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
          exact expression_costs_append B C _ _ hbefore hprevious.2
    · rw [ite_eq_right hlt, spec_ok]
      have hend : index.val = accesses.val.length := by
        have : ¬index.val < accesses.val.length := by simpa [Slice.len] using hlt
        omega
      exact ⟨by simpa only [hend] using hlength, hbefore⟩
  · simp [aliasCount, ExpressionCosts]

theorem lookup_rows_cost (program : policy_invariant.InvariantProgram) (schema : policy_map.MapSchema)
    (access : policy_map.MapAccess) (B C : Nat) (predicates output : List Expression)
    (h : List.Forall₂ (LookupRow program schema access B) predicates output)
    (hc : ∀ predicate ∈ predicates, lookupPredicateCost B access predicate ≤ C) :
    ExpressionCosts B C output := by
  induction h with
  | nil => simp [ExpressionCosts]
  | @cons predicate expression predicates expressions hhead _ ih =>
    intro value hmem
    rcases List.mem_cons.mp hmem with rfl | hm
    · exact le_trans hhead.2.2 (hc _ (by simp))
    · exact ih (fun predicate hp => hc predicate (by simp [hp])) value hm

theorem lookup_expression_cost_loop_spec (program : policy_invariant.InvariantProgram)
    (schema : policy_map.MapSchema) (accesses : Slice policy_map.MapAccess) (predicates : Slice Expression)
    (original : alloc.vec.Vec Expression) (B C : Nat)
    (hpredicates : InputsWF predicates.val) (hkeys : ∀ access ∈ accesses.val, InputsWF access.key.val)
    (hshapes : ∀ access ∈ accesses.val, PolicyMapCoordinates.AccessShape schema.key schema.values access)
    (hdimension : program.dimension.val < Usize.max)
    (htemplate : (templateCoordinates program schema).length < Usize.max)
    (haccesslen : accesses.val.length < Usize.max) (hpredlen : predicates.val.length < Usize.max)
    (hcapacity : original.val.length + accesses.val.length * predicates.val.length < Usize.max)
    (horiginal : ExpressionCosts B C original.val)
    (hcost : ∀ access ∈ accesses.val, ∀ predicate ∈ predicates.val, lookupPredicateCost B access predicate ≤ C) :
    policy_map.map_lookup_constraints_loop0 program schema accesses predicates original 0#usize
      ⦃ result => match result with
        | .None => True
        | .Some output => output.val.length = original.val.length + accesses.val.length * predicates.val.length ∧
            ExpressionCosts B C output.val ⦄ := by
  unfold policy_map.map_lookup_constraints_loop0
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec Expression × Std.Usize => accesses.val.length - s.2.val)
    (inv := fun s : alloc.vec.Vec Expression × Std.Usize => s.2.val ≤ accesses.val.length ∧
      s.1.val.length = original.val.length + s.2.val * predicates.val.length ∧ ExpressionCosts B C s.1.val)
  · rintro ⟨output, access⟩ ⟨hile, hlength, hbefore⟩
    dsimp only at *
    unfold policy_map.map_lookup_constraints_loop0.body
    by_cases hlt : access < Slice.len accesses
    · rw [ite_eq_left hlt]
      have hi : access.val < accesses.val.length := by simpa [Slice.len] using hlt
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec accesses access hi), ok_bind]
      apply WP.spec_bind (lookup_constraints_spec program schema (accesses.val[access.val]'hi) predicates B
        hpredicates (hkeys _ (List.getElem_mem hi)) (hshapes _ (List.getElem_mem hi))
        hdimension htemplate hpredlen)
      intro lookupResult hlookup
      cases lookupResult with
      | None => simp
      | Some lookups =>
        have hlookuplen : lookups.val.length = predicates.val.length := hlookup.length_eq.symm
        apply WP.spec_bind (lookup_append_spec output lookups (by
          rw [hlength, hlookuplen]
          have : (access.val + 1) * predicates.val.length ≤ accesses.val.length * predicates.val.length :=
            Nat.mul_le_mul_right _ (by omega)
          simp only [Nat.add_mul, Nat.one_mul] at this
          omega))
        intro next hnext
        apply WP.spec_bind (Usize.add_spec (x := access) (y := 1#usize) (by simp; omega))
        intro access1 haccess1
        have hv : access1.val = access.val + 1 := by simpa using haccess1
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
        · rw [hnext, List.length_append, hlength, hlookuplen, hv]
          ring
        · rw [hnext]
          exact expression_costs_append B C _ _ hbefore
            (lookup_rows_cost program schema _ B C _ _ hlookup (hcost _ (List.getElem_mem hi)))
    · rw [ite_eq_right hlt, spec_ok]
      have hend : access.val = accesses.val.length := by
        have : ¬access.val < accesses.val.length := by simpa [Slice.len] using hlt
        omega
      exact ⟨by simpa only [hend] using hlength, hbefore⟩
  · exact ⟨by simp, by simp, horiginal⟩

theorem map_lookup_cost_spec (program : policy_invariant.InvariantProgram) (schema : policy_map.MapSchema)
    (accesses : Slice policy_map.MapAccess) (predicates : Slice Expression) (B C : Nat)
    (hpredicates : InputsWF predicates.val) (hkeys : ∀ access ∈ accesses.val, InputsWF access.key.val)
    (hshapes : ∀ access ∈ accesses.val, PolicyMapCoordinates.AccessShape schema.key schema.values access)
    (hdimension : program.dimension.val < Usize.max)
    (htemplate : (templateCoordinates program schema).length < Usize.max)
    (haccesslen : accesses.val.length < Usize.max) (hpredlen : predicates.val.length < Usize.max)
    (hcapacity : aliasCount accesses.val accesses.val.length + accesses.val.length * predicates.val.length < Usize.max)
    (halias : AliasSourceCost B C accesses.val)
    (hlookup : ∀ access ∈ accesses.val, ∀ predicate ∈ predicates.val, lookupPredicateCost B access predicate ≤ C) :
    policy_map.map_lookup_constraints program schema accesses predicates ⦃ result => match result with
      | .None => True
      | .Some output => ExpressionCosts B C output.val ⦄ := by
  unfold policy_map.map_lookup_constraints
  apply WP.spec_bind (map_predicates_valid_spec program schema predicates hpredlen htemplate)
  intro valid _
  cases valid with
  | false => simp
  | true =>
    simp only [↓reduceIte]
    apply WP.spec_bind (map_alias_cost_spec accesses B C hkeys (by
      intro access hmem
      have hs := (hshapes access hmem).1
      have ht : program.state.val.length + schema.key.val.length + schema.values.val.length < Usize.max := by
        simpa only [templateCoordinates, List.length_append] using htemplate
      omega) haccesslen (by omega) halias)
    intro aliasResult haliasResult
    cases aliasResult with
    | None => simp
    | Some aliases =>
      apply spec_mono (lookup_expression_cost_loop_spec program schema accesses predicates aliases B C
        hpredicates hkeys hshapes hdimension htemplate haccesslen hpredlen
        (by simpa only [haliasResult.1] using hcapacity) haliasResult.2 hlookup)
      intro result hresult
      cases result with
      | None => trivial
      | Some output => exact hresult.2

end SemArb.Realization.PolicyMapStorage
