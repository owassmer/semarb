import SemArb.Realization.PolicyMapClaims
import SemArb.Realization.PolicyMapSuccessor

/-! Map lookups supply instances of a proved invariant. Their original global and key
environment is preserved, and the event's source support cannot refer to an arbitrary
cell selected only for an induction proof. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace SemArb.Realization.PolicyMapPremises

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.PolicyOperator
open SemArb.Realization.PolicyInvariant SemArb.Realization.PolicyExpression
open SemArb.Realization.PolicyEvent SemArb.Realization.PolicySubstitution
open SemArb.Realization.PolicyMapCoordinates SemArb.Realization.PolicyMapSubstitution
open SemArb.Realization.PolicyMapSuccessor SemArb.Realization.PolicyMapClaims
open SemArb.Realization.PolicyInvariantProgram SemArb.Realization.PolicyProgram

def ExpressionIndependent (templates : List Std.Usize) (expression : Expression) : Prop :=
  ∀ coordinate ∈ templates, CoordinateFree coordinate expression

theorem event_scope_loop_spec (templates : alloc.vec.Vec Std.Usize) (expressions : alloc.vec.Vec Expression)
    (valid : Bool) (hlen : expressions.val.length < Usize.max)
    (htemplates : templates.val.length < Usize.max) :
    policy_map.map_event_scope_valid_loop templates expressions valid 0#usize
      ⦃ result => result = true → valid = true ∧
        ∀ expression ∈ expressions.val, ExpressionIndependent templates.val expression ⦄ := by
  unfold policy_map.map_event_scope_valid_loop
  apply loop.spec_decr_nat
    (measure := fun s : Bool × Std.Usize => expressions.val.length - s.2.val)
    (inv := fun s : Bool × Std.Usize => s.2.val ≤ expressions.val.length ∧
      (s.1 = true → valid = true ∧ SourcePrefix (ExpressionIndependent templates.val)
        expressions.val s.2.val))
  · rintro ⟨current, index⟩ ⟨hile, hbefore⟩
    dsimp only at *
    unfold policy_map.map_event_scope_valid_loop.body
    by_cases hlt : index < alloc.vec.Vec.len expressions
    · rw [ite_eq_left hlt]
      have hi : index.val < expressions.val.length := by simpa [alloc.vec.Vec.len] using hlt
      cases current with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        rw [alloc.vec.Vec.index_slice_index,
          eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec expressions index hi), ok_bind]
        apply WP.spec_bind (independent_spec (expressions.val[index.val]'hi)
          (alloc.vec.Vec.deref templates) (by simpa [alloc.vec.Vec.deref] using htemplates))
        intro nextValid hnextValid
        apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
        intro index1 hindex1
        have hv : index1.val = index.val + 1 := by simpa using hindex1
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro hvalid
        refine ⟨(hbefore rfl).1, ?_⟩
        rw [hv, source_prefix_succ _ _ _ hi]
        refine ⟨(hbefore rfl).2, ?_⟩
        simpa only [ExpressionIndependent, alloc.vec.Vec.deref, Slice.from_val] using hnextValid.mp hvalid
    · rw [ite_eq_right hlt, spec_ok]
      have hend : index.val = expressions.val.length := by
        have : ¬index.val < expressions.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      intro hv
      exact ⟨(hbefore hv).1, (source_prefix_all _ _).mp (by simpa only [hend] using (hbefore hv).2)⟩
  · simp [SourcePrefix]

theorem map_event_scope_valid_spec (program : policy_invariant.InvariantProgram)
    (schema : policy_map.MapSchema) (event : Std.Usize) (hi : event.val < program.events.val.length)
    (htemplates : schema.key.val.length + schema.values.val.length < Usize.max)
    (hconditions : (program.events.val[event.val]'hi).transition.constraints.val.length < Usize.max) :
    policy_map.map_event_scope_valid program schema event ⦃ result => result = true →
      ExpressionIndependent (schema.key.val ++ schema.values.val)
        (program.events.val[event.val]'hi).transition.elapsed ∧
      ∀ expression ∈ (program.events.val[event.val]'hi).transition.constraints.val,
        ExpressionIndependent (schema.key.val ++ schema.values.val) expression ⦄ := by
  unfold policy_map.map_event_scope_valid
  have hinside : ¬event >= alloc.vec.Vec.len program.events := by
    simpa [alloc.vec.Vec.len] using not_le.mpr hi
  rw [ite_eq_right hinside, vector_clone_eq core.clone.CloneUsize schema.key (fun _ _ => rfl), ok_bind]
  apply WP.spec_bind (append_indices_spec schema.key (alloc.vec.Vec.deref schema.values)
    (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using htemplates))
  intro templates htemplatesValue
  have ht : templates.val = schema.key.val ++ schema.values.val := by
    simpa only [alloc.vec.Vec.deref, Slice.from_val] using htemplatesValue
  rw [alloc.vec.Vec.index_slice_index,
    eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec program.events event hi), ok_bind]
  apply WP.spec_bind (independent_spec (program.events.val[event.val]'hi).transition.elapsed
    (alloc.vec.Vec.deref templates) (by simpa [alloc.vec.Vec.deref, ht] using htemplates))
  intro valid hvalid
  apply spec_mono (event_scope_loop_spec templates (program.events.val[event.val]'hi).transition.constraints
    valid hconditions (by simpa only [ht, List.length_append] using htemplates))
  intro result hresult hv
  exact ⟨by simpa only [ExpressionIndependent, alloc.vec.Vec.deref, Slice.from_val, ht]
      using hvalid.mp (hresult hv).1,
    by simpa only [ht] using (hresult hv).2⟩

def LookupPredicateResult (program : policy_invariant.InvariantProgram) (schema : policy_map.MapSchema)
    (access : policy_map.MapAccess) (predicate : Expression) (B : Nat) : opt.Opt Expression → Prop
  | .None => True
  | .Some output => TemplateEstablished program schema predicate ∧
      Represents output (fun env => expressionValue predicate (lookupEnvironment program.dimension schema access env)) ∧
      expressionCost B output ≤ lookupPredicateCost B access predicate

/-- The lookup predicate is the original predicate with exactly the original native key
and lookup amounts bound into its template. The source state stays in the same environment. -/
theorem map_lookup_predicate_spec (program : policy_invariant.InvariantProgram) (schema : policy_map.MapSchema)
    (access : policy_map.MapAccess) (predicate : Expression) (B : Nat)
    (hpredicate : ScalarExprWF predicate) (hkey : InputsWF access.key.val)
    (hshape : PolicyMapCoordinates.AccessShape schema.key schema.values access)
    (hdimension : program.dimension.val < Usize.max)
    (hcapacity : (templateCoordinates program schema).length < Usize.max) :
    policy_map.map_lookup_predicate program schema access predicate
      ⦃ LookupPredicateResult program schema access predicate B ⦄ := by
  have hlength : program.state.val.length + schema.key.val.length + schema.values.val.length < Usize.max := by
    simpa only [templateCoordinates, List.length_append] using hcapacity
  unfold policy_map.map_lookup_predicate
  apply WP.spec_bind (map_template_valid_spec program schema predicate hcapacity)
  intro valid hvalid
  cases valid with
  | false => simp [LookupPredicateResult]
  | true =>
    simp only [↓reduceIte]
    have htemplate := hvalid rfl
    obtain ⟨coordinates, hcoordinates⟩ := htemplate.1
    apply WP.spec_bind (values_at_spec access (by rw [hshape.2.1]; omega))
    intro values hvalues
    apply WP.spec_bind (identity_spec program.dimension hdimension)
    intro identity hidentity
    have hkeyValid : ∀ coordinate ∈ schema.key.val, coordinate.val < identity.val.length := by
      intro coordinate hmem
      rw [hidentity.1]
      exact coordinates_member_bound _ _ _ _ _ hcoordinates coordinate (by
        simp [mapLayout, alloc.vec.Vec.deref, Slice.from_val, lookupCoordinates,
          Std.Array.to_slice, Std.Array.empty, hmem])
    have hvalueValid : ∀ coordinate ∈ schema.values.val, coordinate.val < identity.val.length := by
      intro coordinate hmem
      rw [hidentity.1]
      exact coordinates_member_bound _ _ _ _ _ hcoordinates coordinate (by
        simp [mapLayout, alloc.vec.Vec.deref, Slice.from_val, lookupCoordinates,
          Std.Array.to_slice, Std.Array.empty, hmem])
    apply WP.spec_bind (bind_map_cell_spec schema (alloc.vec.Vec.deref access.key)
      (alloc.vec.Vec.deref values) identity
      (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hshape.1.symm)
      (by simpa only [alloc.vec.Vec.deref, Slice.from_val, hvalues, List.length_map] using hshape.2.1.symm)
      hkeyValid hvalueValid
      (by simp only [alloc.vec.Vec.deref, Slice.from_val, hshape.1]; omega)
      (by simp only [alloc.vec.Vec.deref, Slice.from_val, hvalues, List.length_map, hshape.2.1]; omega))
    intro binding hbinding
    cases binding with
    | None => exact False.elim hbinding
    | Some substitution =>
      have hbinding' : CellBindingResult schema access.key.val values.val identity.val substitution := by
        simpa only [alloc.vec.Vec.deref, Slice.from_val] using hbinding
      have hstorage := lookup_binding_result program.dimension schema access B identity values substitution
        hidentity hvalues hkey hbinding' hshape.1.symm hshape.2.1.symm hkeyValid hvalueValid
      apply spec_mono (substitute_expression_spec predicate (alloc.vec.Vec.deref substitution) hpredicate
        (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hstorage.wf)
        B (lookupSubstitutionCost B access)
        (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hstorage.cost))
      intro result hresult
      cases result with
      | None => trivial
      | Some output =>
        refine ⟨htemplate, ?_, hresult.2⟩
        refine represents_congr _ _ _ hresult.1 ?_
        intro env
        rw [deref_input_environment substitution _ hstorage.wf env, hstorage.environment env]

end SemArb.Realization.PolicyMapPremises
