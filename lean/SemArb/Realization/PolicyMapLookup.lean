import SemArb.Realization.PolicyMapAlias

/-! The executable lookup-premise constructor instantiates every map predicate at every
original access, alongside the native-key alias equalities. These facts are supplied by
one joint map invariant and lookup correspondence, never by extra outcome restrictions. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace SemArb.Realization.PolicyMapLookup

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.PolicyOperator
open SemArb.Realization.PolicyInvariant SemArb.Realization.PolicySubstitution
open SemArb.Realization.PolicyMapCoordinates SemArb.Realization.PolicyMapSubstitution
open SemArb.Realization.PolicyMapSuccessor SemArb.Realization.PolicyMapClaims
open SemArb.Realization.PolicyMapPremises SemArb.Realization.PolicyMapAlias

def ExpressionsHold (expressions : List Expression) (env : Std.Usize → ℚ) : Prop :=
  ∀ expression ∈ expressions, 0 ≤ expressionValue expression env

theorem expressions_hold_append (left right : List Expression) (env : Std.Usize → ℚ) :
    ExpressionsHold (left ++ right) env ↔ ExpressionsHold left env ∧ ExpressionsHold right env := by
  simp only [ExpressionsHold, List.mem_append, or_imp, forall_and]

theorem expressions_hold_cons (head : Expression) (tail : List Expression) (env : Std.Usize → ℚ) :
    ExpressionsHold (head :: tail) env ↔ 0 ≤ expressionValue head env ∧ ExpressionsHold tail env := by
  simp only [ExpressionsHold, List.mem_cons, forall_eq_or_imp]

def LookupRow (program : policy_invariant.InvariantProgram) (schema : policy_map.MapSchema)
    (access : policy_map.MapAccess) (B : Nat) (predicate output : Expression) : Prop :=
  TemplateEstablished program schema predicate ∧
    Represents output (fun env => expressionValue predicate (lookupEnvironment program.dimension schema access env)) ∧
    expressionCost B output ≤ lookupPredicateCost B access predicate

theorem lookup_constraints_spec (program : policy_invariant.InvariantProgram) (schema : policy_map.MapSchema)
    (access : policy_map.MapAccess) (predicates : Slice Expression) (B : Nat)
    (hpredicates : InputsWF predicates.val) (hkey : InputsWF access.key.val)
    (hshape : PolicyMapCoordinates.AccessShape schema.key schema.values access)
    (hdimension : program.dimension.val < Usize.max)
    (hcapacity : (templateCoordinates program schema).length < Usize.max)
    (hlen : predicates.val.length < Usize.max) :
    policy_map.lookup_constraints program schema access predicates ⦃ result => match result with
      | .None => True
      | .Some output => List.Forall₂ (LookupRow program schema access B) predicates.val output.val ⦄ := by
  unfold policy_map.lookup_constraints policy_map.lookup_constraints_loop
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec Expression × Std.Usize => predicates.val.length - s.2.val)
    (inv := fun s : alloc.vec.Vec Expression × Std.Usize => s.2.val ≤ predicates.val.length ∧
      List.Forall₂ (LookupRow program schema access B) (predicates.val.take s.2.val) s.1.val)
  · rintro ⟨output, index⟩ ⟨hile, hbefore⟩
    dsimp only at *
    unfold policy_map.lookup_constraints_loop.body
    by_cases hlt : index < Slice.len predicates
    · rw [ite_eq_left hlt]
      have hi : index.val < predicates.val.length := by simpa [Slice.len] using hlt
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec predicates index hi), ok_bind]
      apply WP.spec_bind (map_lookup_predicate_spec program schema access (predicates.val[index.val]'hi) B
        (hpredicates _ (List.getElem_mem hi)) hkey hshape hdimension hcapacity)
      intro predicateResult hpredicate
      cases predicateResult with
      | None => simp
      | Some predicate =>
        have houtputlen : output.val.length = index.val := by
          have h := hbefore.length_eq
          simp only [List.length_take] at h
          omega
        apply WP.spec_bind (alloc.vec.Vec.push_spec output predicate (by omega))
        intro next hnext
        apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
        intro index1 hindex1
        have hv : index1.val = index.val + 1 := by simpa using hindex1
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [hv, List.take_succ_eq_append_getElem hi, hnext]
        exact List.rel_append hbefore (List.Forall₂.cons hpredicate List.Forall₂.nil)
    · rw [ite_eq_right hlt, spec_ok]
      have hend : index.val = predicates.val.length := by
        have : ¬index.val < predicates.val.length := by simpa [Slice.len] using hlt
        omega
      simpa only [hend, List.take_length] using hbefore
  · simp

theorem lookup_rows_wf (program : policy_invariant.InvariantProgram) (schema : policy_map.MapSchema)
    (access : policy_map.MapAccess) (B : Nat) (predicates output : List Expression)
    (h : List.Forall₂ (LookupRow program schema access B) predicates output) : InputsWF output := by
  induction h with
  | nil => simp [InputsWF]
  | @cons predicate expression predicates expressions hhead _ ih =>
    intro value hmem
    rcases List.mem_cons.mp hmem with rfl | hm
    · exact hhead.2.1.1
    · exact ih value hm

theorem lookup_rows_hold_iff (program : policy_invariant.InvariantProgram) (schema : policy_map.MapSchema)
    (access : policy_map.MapAccess) (B : Nat) (predicates output : List Expression)
    (h : List.Forall₂ (LookupRow program schema access B) predicates output) (env : Std.Usize → ℚ) :
    ExpressionsHold output env ↔
      ExpressionsHold predicates (lookupEnvironment program.dimension schema access env) := by
  induction h with
  | nil => simp [ExpressionsHold]
  | @cons predicate expression predicates expressions hhead _ ih =>
    rw [expressions_hold_cons, expressions_hold_cons,
      represents_value expression _ hhead.2.1 env, ih]

def LookupPredicatesHold (program : policy_invariant.InvariantProgram) (schema : policy_map.MapSchema)
    (accesses : List policy_map.MapAccess) (predicates : List Expression) (env : Std.Usize → ℚ) : Prop :=
  ∀ access ∈ accesses, ExpressionsHold predicates (lookupEnvironment program.dimension schema access env)

def LookupConditions (program : policy_invariant.InvariantProgram) (schema : policy_map.MapSchema)
    (accesses : List policy_map.MapAccess) (predicates : List Expression) (env : Std.Usize → ℚ) : Prop :=
  AliasedLookups accesses env ∧ LookupPredicatesHold program schema accesses predicates env

def LookupExpressions (program : policy_invariant.InvariantProgram) (schema : policy_map.MapSchema)
    (accesses : List policy_map.MapAccess) (predicates output : List Expression) : Prop :=
  InputsWF output ∧ ∀ env, LookupConditions program schema accesses predicates env → ExpressionsHold output env

theorem lookup_append_spec (original added : alloc.vec.Vec Expression)
    (hcapacity : original.val.length + added.val.length < Usize.max) :
    policy_map.map_lookup_constraints_loop0_loop0 original added 0#usize
      ⦃ result => result.val = original.val ++ added.val ⦄ := by
  have heq : policy_map.map_lookup_constraints_loop0_loop0 original added 0#usize =
      policy_map.map_alias_constraints_loop0_loop0 original added 0#usize := rfl
  rw [heq]
  exact alias_append_spec original added hcapacity

theorem lookup_expression_loop_spec (program : policy_invariant.InvariantProgram) (schema : policy_map.MapSchema)
    (accesses : Slice policy_map.MapAccess) (predicates : Slice Expression)
    (original : alloc.vec.Vec Expression) (hpredicates : InputsWF predicates.val)
    (hkeys : ∀ access ∈ accesses.val, InputsWF access.key.val)
    (hshapes : ∀ access ∈ accesses.val, PolicyMapCoordinates.AccessShape schema.key schema.values access)
    (hdimension : program.dimension.val < Usize.max)
    (htemplate : (templateCoordinates program schema).length < Usize.max)
    (haccesslen : accesses.val.length < Usize.max) (hpredlen : predicates.val.length < Usize.max)
    (hcapacity : original.val.length + accesses.val.length * predicates.val.length < Usize.max)
    (horiginal : LookupExpressions program schema accesses.val predicates.val original.val) :
    policy_map.map_lookup_constraints_loop0 program schema accesses predicates original 0#usize
      ⦃ result => match result with
        | .None => True
        | .Some output => output.val.length = original.val.length + accesses.val.length * predicates.val.length ∧
            LookupExpressions program schema accesses.val predicates.val output.val ⦄ := by
  unfold policy_map.map_lookup_constraints_loop0
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec Expression × Std.Usize => accesses.val.length - s.2.val)
    (inv := fun s : alloc.vec.Vec Expression × Std.Usize => s.2.val ≤ accesses.val.length ∧
      s.1.val.length = original.val.length + s.2.val * predicates.val.length ∧
      LookupExpressions program schema accesses.val predicates.val s.1.val)
  · rintro ⟨output, access⟩ ⟨hile, hlength, hbefore⟩
    dsimp only at *
    unfold policy_map.map_lookup_constraints_loop0.body
    by_cases hlt : access < Slice.len accesses
    · rw [ite_eq_left hlt]
      have hi : access.val < accesses.val.length := by simpa [Slice.len] using hlt
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec accesses access hi), ok_bind]
      apply WP.spec_bind (lookup_constraints_spec program schema (accesses.val[access.val]'hi) predicates 0
        hpredicates (hkeys _ (List.getElem_mem hi)) (hshapes _ (List.getElem_mem hi))
        hdimension htemplate hpredlen)
      intro lookupResult hlookup
      cases lookupResult with
      | None => simp
      | Some lookup =>
        have hlookuplen : lookup.val.length = predicates.val.length := hlookup.length_eq.symm
        have hprefix : (access.val + 1) * predicates.val.length ≤ accesses.val.length * predicates.val.length :=
          Nat.mul_le_mul_right predicates.val.length (by omega)
        apply WP.spec_bind (lookup_append_spec output lookup (by rw [hlength, hlookuplen]; nlinarith))
        intro next hnext
        apply WP.spec_bind (Usize.add_spec (x := access) (y := 1#usize) (by simp; omega))
        intro access1 haccess1
        have hv : access1.val = access.val + 1 := by simpa using haccess1
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
        · rw [hnext, List.length_append, hlength, hlookuplen, hv]
          ring
        · have hlookupWf := lookup_rows_wf program schema (accesses.val[access.val]'hi) 0 _ _ hlookup
          refine ⟨?_, ?_⟩
          · intro expression hmem
            rw [hnext] at hmem
            rcases List.mem_append.mp hmem with hm | hm
            · exact hbefore.1 expression hm
            · exact hlookupWf expression hm
          · intro env henv
            rw [hnext, expressions_hold_append]
            exact ⟨hbefore.2 env henv,
              (lookup_rows_hold_iff program schema (accesses.val[access.val]'hi) 0 _ _ hlookup env).mpr
                (henv.2 _ (List.getElem_mem hi))⟩
    · rw [ite_eq_right hlt, spec_ok]
      have hend : access.val = accesses.val.length := by
        have : ¬access.val < accesses.val.length := by simpa [Slice.len] using hlt
        omega
      exact ⟨by simpa only [hend] using hlength, hbefore⟩
  · exact ⟨by simp, by simp, horiginal⟩

theorem map_lookup_constraints_spec (program : policy_invariant.InvariantProgram) (schema : policy_map.MapSchema)
    (accesses : Slice policy_map.MapAccess) (predicates : Slice Expression)
    (hpredicates : InputsWF predicates.val) (hkeys : ∀ access ∈ accesses.val, InputsWF access.key.val)
    (hshapes : ∀ access ∈ accesses.val, PolicyMapCoordinates.AccessShape schema.key schema.values access)
    (hdimension : program.dimension.val < Usize.max)
    (htemplate : (templateCoordinates program schema).length < Usize.max)
    (haccesslen : accesses.val.length < Usize.max) (hpredlen : predicates.val.length < Usize.max)
    (hcapacity : aliasCount accesses.val accesses.val.length + accesses.val.length * predicates.val.length < Usize.max) :
    policy_map.map_lookup_constraints program schema accesses predicates ⦃ result => match result with
      | .None => True
      | .Some output => output.val.length = aliasCount accesses.val accesses.val.length +
            accesses.val.length * predicates.val.length ∧
          LookupExpressions program schema accesses.val predicates.val output.val ⦄ := by
  unfold policy_map.map_lookup_constraints
  apply WP.spec_bind (map_predicates_valid_spec program schema predicates hpredlen htemplate)
  intro valid _hvalid
  cases valid with
  | false => simp
  | true =>
    simp only [↓reduceIte]
    apply WP.spec_bind (map_alias_constraints_spec accesses hkeys (by
      intro access hmem
      have hs := (hshapes access hmem).1
      have htemplateLength : program.state.val.length + schema.key.val.length + schema.values.val.length < Usize.max := by
        simpa only [templateCoordinates, List.length_append] using htemplate
      omega) haccesslen (by omega))
    intro aliasResult halias
    cases aliasResult with
    | None => simp
    | Some aliases =>
      apply spec_mono (lookup_expression_loop_spec program schema accesses predicates aliases hpredicates hkeys hshapes
        hdimension htemplate haccesslen hpredlen (by simpa only [halias.1] using hcapacity) (by
          refine ⟨halias.2.1, ?_⟩
          intro env henv expression hmem
          rw [halias.2.2 env henv.1 expression hmem]))
      intro result hresult
      cases result with
      | None => trivial
      | Some output => exact ⟨by simpa only [halias.1] using hresult.1, hresult.2⟩

end SemArb.Realization.PolicyMapLookup
