import SemArb.Realization.PolicyMapInitialDefault
import SemArb.Realization.PolicyMapEventClaims

/-! Initial cell claims retain the original initial facts and source premises. Extra map
coordinates are unconstrained except for the exact absent-key exclusions; they do not turn
an observation into a continuing bound. Every proposed predicate produces one actual target. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000

namespace SemArb.Realization.PolicyMapInitialClaims

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.PolicyOperator
open SemArb.Realization.PolicyInvariant SemArb.Realization.PolicyInvariantProgram
open SemArb.Realization.PolicyExpression SemArb.Realization.PolicyEvent
open SemArb.Realization.PolicyProgram
open SemArb.Realization.PolicyState SemArb.Realization.PolicyStateCost
open SemArb.Realization.PolicyMapCoordinates SemArb.Realization.PolicyMapSubstitution
open SemArb.Realization.PolicyMapClaims SemArb.Realization.PolicyMapInitial
open SemArb.Realization.PolicyMapInitialDefault SemArb.Realization.PolicyMapLookup
open SemArb.Realization.PolicyMapUnequal SemArb.Realization.PolicyMapStorage
open SemArb.Realization.PolicyMapEventClaims (form_limb_cap_le_cost)

theorem append_initial_premises_spec (original added : alloc.vec.Vec policy_invariant.StateConstraint)
    (hcapacity : original.val.length + added.val.length < Usize.max) :
    policy_map.map_initial_claims_loop0 original added 0#usize
      ⦃ output => output.val = original.val ++ added.val ⦄ := by
  unfold policy_map.map_initial_claims_loop0
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec policy_invariant.StateConstraint × Std.Usize => added.val.length - s.2.val)
    (inv := fun s => s.2.val ≤ added.val.length ∧ s.1.val = original.val ++ added.val.take s.2.val)
  · rintro ⟨current, index⟩ ⟨hile, hcurrent⟩
    dsimp only at *
    unfold policy_map.map_initial_claims_loop0.body
    by_cases hlt : index < alloc.vec.Vec.len added
    · rw [ite_eq_left hlt]
      have hi : index.val < added.val.length := by simpa [alloc.vec.Vec.len] using hlt
      simp only [alloc.vec.Vec.index_slice_index]
      rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec added index hi)]
      simp only [ok_bind, constraint_clone_eq]
      have hcurrentlen : current.val.length = original.val.length + index.val := by
        simp only [hcurrent, List.length_append, List.length_take, Nat.min_eq_left hile]
      apply WP.spec_bind (alloc.vec.Vec.push_spec current (added.val[index.val]'hi) (by omega))
      intro next hnext
      apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
      intro index1 hindex1
      have hv : index1.val = index.val + 1 := by simpa using hindex1
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [hnext, hcurrent, hv, List.take_succ_eq_append_getElem hi, List.append_assoc]
    · rw [ite_eq_right hlt, spec_ok]
      have hend : index.val = added.val.length := by
        have : ¬index.val < added.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      simpa only [hend, List.take_length] using hcurrent
  · simp

def InitialTargetRow (state : List Std.Usize) (program : policy_invariant.InvariantProgram)
    (schema : policy_map.MapSchema) (selected : opt.Opt Std.Usize) (predicate : Expression)
    (target : policy_invariant.StateConstraint) : Prop :=
  (∀ env, constraintValue state target env =
    expressionValue predicate (initialEnvironment program.dimension schema selected env)) ∧
  ∃ expression,
    Represents expression (fun env => expressionValue predicate (initialEnvironment program.dimension schema selected env)) ∧
    expressionCost 0 expression ≤ expressionCost
      (initialBindingCost 0 (initialKeyExpressions schema selected) (initialValueExpressions schema selected)) predicate ∧
    FormRep state (expressionValue expression) (formLimbCap expression) target ∧
    expressionCost 0 target.remainder ≤ remainderCost 0 expression

theorem initial_target_rows_hold_iff (state : List Std.Usize) (program : policy_invariant.InvariantProgram)
    (schema : policy_map.MapSchema) (selected : opt.Opt Std.Usize)
    (predicates : List Expression) (targets : List policy_invariant.StateConstraint)
    (rows : List.Forall₂ (InitialTargetRow state program schema selected) predicates targets)
    (env : Std.Usize → ℚ) : ConstraintsHold state targets env ↔
      ExpressionsHold predicates (initialEnvironment program.dimension schema selected env) := by
  induction rows with
  | nil => simp [ConstraintsHold, ExpressionsHold]
  | @cons predicate target predicates targets hhead _ ih =>
    rw [constraints_hold_cons, expressions_hold_cons, hhead.1 env, ih]

def InitialTargetGroupResult (program : policy_invariant.InvariantProgram) (schema : policy_map.MapSchema)
    (selected : opt.Opt Std.Usize) (predicates : List Expression)
    (state : alloc.vec.Vec Std.Usize) (premises : alloc.vec.Vec policy_invariant.StateConstraint) :
    opt.Opt policy_map.MapClaimGroup → Prop
  | .None => True
  | .Some group => group.state = state ∧ group.claims.bounds = program.bounds ∧
      group.claims.premises = premises ∧
      List.Forall₂ (InitialTargetRow state.val program schema selected) predicates group.claims.targets.val

theorem map_initial_targets_spec (program : policy_invariant.InvariantProgram) (schema : policy_map.MapSchema)
    (predicates : Slice Expression) (selected : opt.Opt Std.Usize) (state : alloc.vec.Vec Std.Usize)
    (premises : alloc.vec.Vec policy_invariant.StateConstraint)
    (valid : InitialValid schema) (source : InitialSourceWF schema)
    (hpredicates : InputsWF predicates.val) (hdimension : program.dimension.val < Usize.max)
    (htemplate : (templateCoordinates program schema).length < Usize.max)
    (hstate : state.val.length < Usize.max) (hpredlen : predicates.val.length < Usize.max)
    (hcapacity : ∀ predicate ∈ predicates.val,
      2 * (expressionCost (initialBindingCost 0 (initialKeyExpressions schema selected)
        (initialValueExpressions schema selected)) predicate + 1) + 4 < Usize.max) :
    policy_map.map_initial_claims_loop1 program.dimension program.state program.initial program.bounds
      program.premises program.events program.wealth schema predicates selected state premises
      0#usize (alloc.vec.Vec.new policy_invariant.StateConstraint)
        ⦃ InitialTargetGroupResult program schema selected predicates.val state premises ⦄ := by
  unfold policy_map.map_initial_claims_loop1
  apply loop.spec_decr_nat
    (measure := fun s : Std.Usize × alloc.vec.Vec policy_invariant.StateConstraint => predicates.val.length - s.1.val)
    (inv := fun s => s.1.val ≤ predicates.val.length ∧
      List.Forall₂ (InitialTargetRow state.val program schema selected) (predicates.val.take s.1.val) s.2.val)
  · rintro ⟨index, targets⟩ ⟨hile, hbefore⟩
    dsimp only at *
    unfold policy_map.map_initial_claims_loop1.body
    by_cases hlt : index < Slice.len predicates
    · rw [ite_eq_left hlt]
      have hi : index.val < predicates.val.length := by simpa [Slice.len] using hlt
      have hclone : opt.Opt.Insts.CoreCloneClone.clone core.clone.CloneUsize selected = ok selected := by
        cases selected <;> simp [opt.Opt.Insts.CoreCloneClone.clone, core.clone.impls.CloneUsize.clone]
      rw [hclone, ok_bind, eq_ok_of_spec_eq (Slice.index_usize_spec predicates index hi), ok_bind]
      apply WP.spec_bind (map_initial_predicate_spec program schema selected (predicates.val[index.val]'hi)
        0 valid source (hpredicates _ (List.getElem_mem hi)) hdimension htemplate)
      intro predicateResult hresult
      cases predicateResult with
      | None => simp [InitialTargetGroupResult]
      | Some predicate =>
        have hrepresentation := hresult.2.2.1
        have hcost := hresult.2.2.2
        apply WP.spec_bind (state_form_storage_spec (alloc.vec.Vec.deref state) predicate 0
          hrepresentation.1 (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hstate) (by
            have := hcapacity _ (List.getElem_mem hi)
            have := form_limb_cap_le_cost predicate 0
            omega))
        intro form hform
        have htargetlen : targets.val.length = index.val := by
          have h := hbefore.length_eq
          simp only [List.length_take] at h
          omega
        apply WP.spec_bind (alloc.vec.Vec.push_spec targets form (by omega))
        intro next hnext
        apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
        intro index1 hindex1
        have hv : index1.val = index.val + 1 := by simpa using hindex1
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [hv, List.take_succ_eq_append_getElem hi, hnext]
        apply List.rel_append hbefore
        refine List.Forall₂.cons ⟨?_, predicate, hrepresentation, hcost, ?_, hform.2⟩ List.Forall₂.nil
        · intro env
          simpa only [alloc.vec.Vec.deref, Slice.from_val, represents_value predicate _ hrepresentation env]
            using hform.1.2.2 env
        · simpa only [alloc.vec.Vec.deref, Slice.from_val] using hform.1
    · rw [ite_eq_right hlt]
      rw [vector_clone_eq (opt.Opt.Insts.CoreCloneClone policy_interval.ScalarInterval.Insts.CoreCloneClone)
        program.bounds (fun bound _ => bound_clone_eq bound), ok_bind, spec_ok]
      have hend : index.val = predicates.val.length := by
        have : ¬index.val < predicates.val.length := by simpa [Slice.len] using hlt
        omega
      exact ⟨rfl, rfl, rfl, by simpa only [hend, List.take_length] using hbefore⟩
  · simp

def InitialSupport (program : policy_invariant.InvariantProgram) (env : Std.Usize → ℚ) : Prop :=
  ConstraintsHold program.state.val program.initial.val env ∧
    ConstraintsHold program.state.val program.premises.val env

def DefaultSupport (schema : policy_map.MapSchema) (selected : opt.Opt Std.Usize) (env : Std.Usize → ℚ) : Prop :=
  match selected with
  | .None => templateKey schema env ∉ initialKeys schema
  | .Some _ => True

def initialPremiseCount (program : policy_invariant.InvariantProgram) (schema : policy_map.MapSchema)
    (selected : opt.Opt Std.Usize) : Nat :=
  program.initial.val.length + program.premises.val.length +
    match selected with | .None => schema.initial.val.length | .Some _ => 0

/-- Exact source-row ancestry is retained for independent storage closure. The optional
extra rows are the actual default-exclusion constructor, not caller-supplied premises. -/
def InitialPremiseOrigin (program : policy_invariant.InvariantProgram) (schema : policy_map.MapSchema)
    (selected : opt.Opt Std.Usize) (state : alloc.vec.Vec Std.Usize)
    (premises : alloc.vec.Vec policy_invariant.StateConstraint) : Prop :=
  ∃ initial original : alloc.vec.Vec policy_invariant.StateConstraint,
    List.Forall₂ (LiftedConstraint program.state.val.length state.val.length) program.initial.val initial.val ∧
    List.Forall₂ (LiftedConstraint program.state.val.length state.val.length) program.premises.val original.val ∧
    match selected with
    | .Some _ => premises.val = initial.val ++ original.val
    | .None => ∃ outside : alloc.vec.Vec Expression, ∃ support : alloc.vec.Vec policy_invariant.StateConstraint,
        List.Forall₂ (DefaultRow schema 0) schema.initial.val outside.val ∧
        support.val = initial.val ++ original.val ∧
        policy_map.append_predicates (alloc.vec.Vec.deref state) support (alloc.vec.Vec.deref outside) = ok premises

structure InitialGroupEstablished (program : policy_invariant.InvariantProgram) (schema : policy_map.MapSchema)
    (predicates : Slice Expression) (selected : opt.Opt Std.Usize) (group : policy_map.MapClaimGroup) : Prop where
  state : ClaimStateEstablished program schema (Std.Array.empty policy_map.MapAccess).to_slice group.state
  bounds : group.claims.bounds = program.bounds
  predicate_scope : ∀ predicate ∈ predicates.val, TemplateEstablished program schema predicate
  target_count : group.claims.targets.val.length = predicates.val.length
  premise_count : group.claims.premises.val.length = initialPremiseCount program schema selected
  premises : ∀ env, ConstraintsHold group.state.val group.claims.premises.val env ↔
    InitialSupport program env ∧ DefaultSupport schema selected env
  targets : ∀ env, ConstraintsHold group.state.val group.claims.targets.val env ↔
    ExpressionsHold predicates.val (initialEnvironment program.dimension schema selected env)
  target_rows : List.Forall₂ (InitialTargetRow group.state.val program schema selected)
    predicates.val group.claims.targets.val
  premise_origin : InitialPremiseOrigin program schema selected group.state group.claims.premises

structure InitialClaimSourceStorage (program : policy_invariant.InvariantProgram) (schema : policy_map.MapSchema)
    (predicates : Slice Expression) (selected : opt.Opt Std.Usize) (D : Nat) : Prop where
  dimension : program.dimension.val < Usize.max
  layout_length : (templateCoordinates program schema).length < Usize.max
  predicate_length : predicates.val.length < Usize.max
  premise_capacity : program.initial.val.length + program.premises.val.length + schema.initial.val.length < Usize.max
  predicate_representation : InputsWF predicates.val
  predicate_cost : ∀ predicate ∈ predicates.val,
    expressionCost (initialBindingCost 0 (initialKeyExpressions schema selected)
      (initialValueExpressions schema selected)) predicate ≤ D
  default_cost : ∀ cell ∈ schema.initial.val,
    keyComparisonCost 0 (schema.key.val.map amount.ScalarExpr.Input)
      (cell.key.val.map amount.ScalarExpr.Const) schema.key.val.length + 1 ≤ D
  form_capacity : 2 * (D + 1) + 4 < Usize.max

theorem default_rows_cost (schema : policy_map.MapSchema) (B C : Nat)
    (cells : List policy_map.MapCell) (expressions : List Expression)
    (rows : List.Forall₂ (DefaultRow schema B) cells expressions)
    (hcost : ∀ cell ∈ cells, keyComparisonCost B (schema.key.val.map amount.ScalarExpr.Input)
      (cell.key.val.map amount.ScalarExpr.Const) schema.key.val.length + 1 ≤ C) : ExpressionCosts B C expressions := by
  induction rows with
  | nil => simp [ExpressionCosts]
  | @cons cell expression cells expressions hhead _ ih =>
    intro value member
    rcases List.mem_cons.mp member with rfl | hm
    · exact le_trans hhead.2 (hcost _ (by simp))
    · exact ih (fun cell hc => hcost cell (by simp [hc])) value hm

theorem map_initial_claims_spec (program : policy_invariant.InvariantProgram) (schema : policy_map.MapSchema)
    (predicates : Slice Expression) (selected : opt.Opt Std.Usize) (D : Nat)
    (valid : InitialValid schema) (source : InitialSourceWF schema)
    (hr : InitialClaimSourceStorage program schema predicates selected D) :
    policy_map.map_initial_claims program schema predicates selected ⦃ result => match result with
      | .None => True
      | .Some group => InitialGroupEstablished program schema predicates selected group ⦄ := by
  have hlength : program.state.val.length + schema.key.val.length + schema.values.val.length < Usize.max := by
    simpa only [templateCoordinates, List.length_append] using hr.layout_length
  have hinitial : program.initial.val.length < Usize.max := by have := hr.premise_capacity; omega
  have hpremises : program.premises.val.length < Usize.max := by have := hr.premise_capacity; omega
  have hcells : schema.initial.val.length < Usize.max := by have := hr.premise_capacity; omega
  unfold policy_map.map_initial_claims
  apply WP.spec_bind (map_predicates_valid_spec program schema predicates hr.predicate_length hr.layout_length)
  intro predicatesValid hpredicates
  cases predicatesValid with
  | false => simp
  | true =>
    simp only [↓reduceIte, lift, ok_bind]
    apply WP.spec_bind (claim_state_spec program schema (Std.Array.empty policy_map.MapAccess).to_slice
      (by simp [Std.Array.to_slice, Std.Array.empty]; omega)
      (by simpa [mapLayout, lookupCoordinates, Std.Array.to_slice, Std.Array.empty,
        templateCoordinates] using hr.layout_length) hinitial hpremises)
    intro stateResult hstate
    cases stateResult with
    | None => simp
    | Some state =>
      change ClaimStateEstablished program schema (Std.Array.empty policy_map.MapAccess).to_slice state at hstate
      have layout : state.val = templateCoordinates program schema := by
        simpa [mapLayout, lookupCoordinates, Std.Array.to_slice, Std.Array.empty,
          alloc.vec.Vec.deref, Slice.from_val, templateCoordinates] using hstate.coordinates.layout
      have state_length : state.val.length < Usize.max := by simpa only [layout] using hr.layout_length
      apply WP.spec_bind (lift_constraints_spec (alloc.vec.Vec.len program.state) (alloc.vec.Vec.len state)
        (alloc.vec.Vec.deref program.initial)
        (by simpa [alloc.vec.Vec.len] using state_length)
        (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hinitial))
      intro initialResult hinitialResult
      cases initialResult with
      | None => simp
      | Some initial =>
        have initial_count : initial.val.length = program.initial.val.length := by
          simpa only [alloc.vec.Vec.deref, Slice.from_val] using hinitialResult.2.length_eq.symm
        have initial_support (env : Std.Usize → ℚ) :
            ConstraintsHold state.val initial.val env ↔ ConstraintsHold program.state.val program.initial.val env := by
          have rows : List.Forall₂ (LiftedConstraint program.state.val.length
              (program.state.val ++ (schema.key.val ++ schema.values.val)).length) program.initial.val initial.val := by
            simpa [alloc.vec.Vec.len, alloc.vec.Vec.deref, Slice.from_val, layout,
              templateCoordinates, List.append_assoc] using hinitialResult.2
          simpa only [layout, templateCoordinates, List.append_assoc] using
            lifted_constraints_hold_iff program.state.val (schema.key.val ++ schema.values.val) _ _ rows env
        apply WP.spec_bind (lift_constraints_spec (alloc.vec.Vec.len program.state) (alloc.vec.Vec.len state)
          (alloc.vec.Vec.deref program.premises)
          (by simpa [alloc.vec.Vec.len] using state_length)
          (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hpremises))
        intro sourceResult hsourceResult
        cases sourceResult with
        | None => simp
        | Some original =>
          have original_count : original.val.length = program.premises.val.length := by
            simpa only [alloc.vec.Vec.deref, Slice.from_val] using hsourceResult.2.length_eq.symm
          have original_support (env : Std.Usize → ℚ) :
              ConstraintsHold state.val original.val env ↔ ConstraintsHold program.state.val program.premises.val env := by
            have rows : List.Forall₂ (LiftedConstraint program.state.val.length
                (program.state.val ++ (schema.key.val ++ schema.values.val)).length) program.premises.val original.val := by
              simpa [alloc.vec.Vec.len, alloc.vec.Vec.deref, Slice.from_val, layout,
                templateCoordinates, List.append_assoc] using hsourceResult.2
            simpa only [layout, templateCoordinates, List.append_assoc] using
              lifted_constraints_hold_iff program.state.val (schema.key.val ++ schema.values.val) _ _ rows env
          apply WP.spec_bind (append_initial_premises_spec initial original (by
            rw [initial_count, original_count]; have := hr.premise_capacity; omega))
          intro support hsupport
          have support_count : support.val.length = program.initial.val.length + program.premises.val.length := by
            simp only [hsupport, List.length_append, initial_count, original_count]
          have support_meaning (env : Std.Usize → ℚ) : ConstraintsHold state.val support.val env ↔ InitialSupport program env := by
            rw [hsupport, constraints_hold_append, initial_support env, original_support env]
            rfl
          have finish (premises : alloc.vec.Vec policy_invariant.StateConstraint)
              (count : premises.val.length = initialPremiseCount program schema selected)
              (meaning : ∀ env, ConstraintsHold state.val premises.val env ↔ InitialSupport program env ∧ DefaultSupport schema selected env)
              (origin : InitialPremiseOrigin program schema selected state premises) :
              policy_map.map_initial_claims_loop1 program.dimension program.state program.initial program.bounds
                program.premises program.events program.wealth schema predicates selected state premises
                0#usize (alloc.vec.Vec.new policy_invariant.StateConstraint)
                  ⦃ result => match result with
                    | .None => True
                    | .Some group => InitialGroupEstablished program schema predicates selected group ⦄ := by
            apply spec_mono (map_initial_targets_spec program schema predicates selected state premises valid source
              hr.predicate_representation hr.dimension hr.layout_length state_length hr.predicate_length
              (by intro predicate hp; have := hr.predicate_cost predicate hp; have := hr.form_capacity; omega))
            intro result hresult
            cases result with
            | None => trivial
            | Some group =>
              refine ⟨?_, hresult.2.1, hpredicates rfl, hresult.2.2.2.length_eq.symm, ?_, ?_, ?_, ?_, ?_⟩
              · simpa only [hresult.1] using hstate
              · simpa only [hresult.2.2.1] using count
              · simpa only [hresult.1, hresult.2.2.1] using meaning
              · intro env
                simpa only [hresult.1] using initial_target_rows_hold_iff state.val program schema selected
                  predicates.val group.claims.targets.val hresult.2.2.2 env
              · simpa only [hresult.1] using hresult.2.2.2
              · simpa only [hresult.1, hresult.2.2.1] using origin
          cases selected with
          | Some index =>
            simp only [ok_bind, Bool.false_eq_true, ↓reduceIte]
            have equal : policy_map.map_initial_claims_loop2 = policy_map.map_initial_claims_loop1 := rfl
            rw [equal]
            apply finish support (by simpa only [initialPremiseCount, Nat.add_zero] using support_count)
            · intro env
              simpa only [DefaultSupport, and_true] using support_meaning env
            · refine ⟨initial, original, ?_, ?_, hsupport⟩
              · simpa [alloc.vec.Vec.len, alloc.vec.Vec.deref, Slice.from_val] using hinitialResult.2
              · simpa [alloc.vec.Vec.len, alloc.vec.Vec.deref, Slice.from_val] using hsourceResult.2
          | None =>
            simp only [ok_bind, ↓reduceIte]
            apply WP.spec_bind (map_default_constraints_spec schema 0 valid source (by omega) hcells)
            intro outsideResult houtside
            cases outsideResult with
            | None => exact False.elim houtside
            | Some outside =>
              have outside_count : outside.val.length = schema.initial.val.length := houtside.length_eq.symm
              have outside_cost := default_rows_cost schema 0 D schema.initial.val outside.val houtside hr.default_cost
              have appended := append_predicates_spec (alloc.vec.Vec.deref state) support (alloc.vec.Vec.deref outside)
                (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using state_length)
                (by simpa only [alloc.vec.Vec.deref, Slice.from_val, support_count, outside_count] using hr.premise_capacity)
                (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using default_rows_wf schema 0 _ _ houtside)
                (by intro expression member
                    have hc := outside_cost expression (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using member)
                    have := form_limb_cap_le_cost expression 0
                    have := hr.form_capacity
                    omega)
              obtain ⟨premises, run, hp⟩ := exists_ok_of_spec appended
              simp only [run, ok_bind]
              simp only [alloc.vec.Vec.deref, Slice.from_val] at hp
              apply finish premises (by simpa only [initialPremiseCount, support_count, outside_count] using hp.1)
              · intro env
                rw [hp.2 env, support_meaning env]
                exact and_congr Iff.rfl (default_inventory_exclusion schema 0 outside.val houtside env)
              · refine ⟨initial, original, ?_, ?_, outside, support, houtside, hsupport, run⟩
                · simpa [alloc.vec.Vec.len, alloc.vec.Vec.deref, Slice.from_val] using hinitialResult.2
                · simpa [alloc.vec.Vec.len, alloc.vec.Vec.deref, Slice.from_val] using hsourceResult.2

end SemArb.Realization.PolicyMapInitialClaims
