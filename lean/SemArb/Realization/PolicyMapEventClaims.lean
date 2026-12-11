import SemArb.Realization.PolicyMapUnequal
import SemArb.Realization.PolicyMapStorage
import SemArb.Realization.PolicyProgramResources

/-! A native map event keeps the original global support and adds only instances of the
joint invariant. Selected cells and an arbitrary unequal cell see the same simultaneous
global successor. The expressions below are the actual executable claim construction. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000

namespace SemArb.Realization.PolicyMapEventClaims

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.PolicyOperator
open SemArb.Realization.PolicyInvariant SemArb.Realization.PolicyInvariantProgram
open SemArb.Realization.PolicyEvent SemArb.Realization.PolicyEventClaims
open SemArb.Realization.PolicyProgram SemArb.Realization.PolicyProgramVerification
open SemArb.Realization.PolicyProgramResources SemArb.Realization.PolicyState
open SemArb.Realization.PolicyStateCost SemArb.Realization.PolicySubstitution
open SemArb.Realization.PolicyMapCoordinates SemArb.Realization.PolicyMapSubstitution
open SemArb.Realization.PolicyMapClaims SemArb.Realization.PolicyMapSuccessor
open SemArb.Realization.PolicyMapPremises SemArb.Realization.PolicyMapAlias
open SemArb.Realization.PolicyMapLookup SemArb.Realization.PolicyMapUnequal
open SemArb.Realization.PolicyMapStorage

theorem form_limb_cap_le_cost (expression : Expression) (B : Nat) :
    formLimbCap expression ≤ expressionCost B expression := by
  induction expression with
  | Const q => simp [formLimbCap, expressionCost]
  | Input i => simp [formLimbCap, expressionCost]
  | Add a b iha ihb =>
    simp only [formLimbCap, expressionCost]
    omega
  | Neg a iha =>
    simp only [formLimbCap, expressionCost]
    omega
  | Mul a b iha ihb =>
    cases a <;> cases b <;> simp_all only [formLimbCap, expressionCost] <;> omega
  | DivOr a b c iha ihb ihc => simp [formLimbCap]
  | Least a b iha ihb => simp [formLimbCap]
  | Greatest a b iha ihb => simp [formLimbCap]
  | IfLe a b c d iha ihb ihc ihd => simp [formLimbCap]
  | Round mode q a iha => simp [formLimbCap]

def TargetRow (state : List Std.Usize) (program : policy_invariant.InvariantProgram)
    (source : policy_invariant.InvariantEvent) (hwf : TransitionWF source.transition)
    (schema : policy_map.MapSchema) (accesses : List policy_map.MapAccess)
    (selected : opt.Opt Std.Usize) (predicate : Expression)
    (target : policy_invariant.StateConstraint) : Prop :=
  (∀ env, constraintValue state target env = expressionValue predicate
    (eventEnvironment program.dimension source hwf schema accesses selected env)) ∧
  ∃ expression,
    Represents expression (fun env => expressionValue predicate
      (eventEnvironment program.dimension source hwf schema accesses selected env)) ∧
    expressionCost 0 expression ≤ eventPredicateCost 0 source accesses selected predicate ∧
    FormRep state (expressionValue expression) (formLimbCap expression) target ∧
    expressionCost 0 target.remainder ≤ remainderCost 0 expression

theorem target_rows_hold_iff (state : List Std.Usize) (program : policy_invariant.InvariantProgram)
    (source : policy_invariant.InvariantEvent) (hwf : TransitionWF source.transition)
    (schema : policy_map.MapSchema) (accesses : List policy_map.MapAccess)
    (selected : opt.Opt Std.Usize) (predicates : List Expression)
    (targets : List policy_invariant.StateConstraint)
    (rows : List.Forall₂ (TargetRow state program source hwf schema accesses selected) predicates targets)
    (env : Std.Usize → ℚ) :
    ConstraintsHold state targets env ↔ ExpressionsHold predicates
      (eventEnvironment program.dimension source hwf schema accesses selected env) := by
  induction rows with
  | nil => simp [ConstraintsHold, ExpressionsHold]
  | @cons predicate target predicates targets hhead _ ih =>
    rw [constraints_hold_cons, expressions_hold_cons, hhead.1 env, ih]

def TargetGroupResult (program : policy_invariant.InvariantProgram)
    (source : policy_invariant.InvariantEvent) (hwf : TransitionWF source.transition)
    (schema : policy_map.MapSchema) (accesses : List policy_map.MapAccess)
    (selected : opt.Opt Std.Usize) (predicates : List Expression)
    (state : alloc.vec.Vec Std.Usize) (bounds : alloc.vec.Vec Bound)
    (premises : alloc.vec.Vec policy_invariant.StateConstraint) : opt.Opt policy_map.MapClaimGroup → Prop
  | .None => True
  | .Some group => group.state = state ∧ group.claims.bounds = bounds ∧ group.claims.premises = premises ∧
      List.Forall₂ (TargetRow state.val program source hwf schema accesses selected)
        predicates group.claims.targets.val

theorem map_event_targets_spec (program : policy_invariant.InvariantProgram) (event : Std.Usize)
    (hevent : event.val < program.events.val.length)
    (hwf : TransitionWF (program.events.val[event.val]'hevent).transition)
    (schema : policy_map.MapSchema) (accesses : Slice policy_map.MapAccess)
    (selected : opt.Opt Std.Usize) (predicates : Slice Expression)
    (state : alloc.vec.Vec Std.Usize) (bounds : alloc.vec.Vec Bound)
    (premises : alloc.vec.Vec policy_invariant.StateConstraint)
    (hpredicates : InputsWF predicates.val)
    (haccesses : ∀ access ∈ accesses.val, AccessRepresentation access)
    (hdimension : program.dimension.val < Usize.max)
    (hlen : accesses.val.length < Usize.max)
    (hlayout : (mapLayout program.state.val schema accesses.val).length < Usize.max)
    (hstate : state.val.length < Usize.max) (hpredlen : predicates.val.length < Usize.max)
    (hupdated : (program.events.val[event.val]'hevent).updated.val.length < Usize.max)
    (hpaths : ∀ path ∈ (program.events.val[event.val]'hevent).transition.coordinates.val,
      path.postings.val.length < Usize.max)
    (hcapacity : ∀ predicate ∈ predicates.val,
      2 * (eventPredicateCost 0 (program.events.val[event.val]'hevent) accesses.val selected predicate + 1) + 4 < Usize.max) :
    policy_map.map_event_claims_loop0 program.dimension program.state program.initial program.bounds
      program.premises program.events program.wealth schema accesses predicates event selected state bounds premises
      (alloc.vec.Vec.new policy_invariant.StateConstraint) 0#usize
      ⦃ TargetGroupResult program (program.events.val[event.val]'hevent) hwf schema accesses.val selected
        predicates.val state bounds premises ⦄ := by
  unfold policy_map.map_event_claims_loop0
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec policy_invariant.StateConstraint × Std.Usize => predicates.val.length - s.2.val)
    (inv := fun s : alloc.vec.Vec policy_invariant.StateConstraint × Std.Usize =>
      s.2.val ≤ predicates.val.length ∧
      List.Forall₂ (TargetRow state.val program (program.events.val[event.val]'hevent) hwf schema accesses.val selected)
        (predicates.val.take s.2.val) s.1.val)
  · rintro ⟨targets, index⟩ ⟨hile, hbefore⟩
    dsimp only at *
    unfold policy_map.map_event_claims_loop0.body
    by_cases hlt : index < Slice.len predicates
    · rw [ite_eq_left hlt]
      have hi : index.val < predicates.val.length := by simpa [Slice.len] using hlt
      have hclone : opt.Opt.Insts.CoreCloneClone.clone core.clone.CloneUsize selected = ok selected := by
        cases selected <;> simp [opt.Opt.Insts.CoreCloneClone.clone, core.clone.impls.CloneUsize.clone]
      rw [hclone, ok_bind, eq_ok_of_spec_eq (Slice.index_usize_spec predicates index hi), ok_bind]
      apply WP.spec_bind (map_event_predicate_spec program event hevent hwf schema accesses selected
        (predicates.val[index.val]'hi) 0 (hpredicates _ (List.getElem_mem hi)) haccesses
        hdimension hlen hlayout hupdated hpaths)
      intro predicateResult hresult
      cases predicateResult with
      | None => simp [TargetGroupResult]
      | Some predicate =>
        have hrepresentation := hresult.2.2.2.1
        have hcost := hresult.2.2.2.2
        apply WP.spec_bind (state_form_storage_spec (alloc.vec.Vec.deref state) predicate 0
          hrepresentation.1 (by simpa [alloc.vec.Vec.deref] using hstate) (by
            have hcap := hcapacity _ (List.getElem_mem hi)
            have hlimb := form_limb_cap_le_cost predicate 0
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
        refine List.Forall₂.cons ?_ List.Forall₂.nil
        refine ⟨?_, predicate, hrepresentation, hcost, ?_, hform.2⟩
        · intro env
          simpa only [alloc.vec.Vec.deref, Slice.from_val, represents_value predicate _ hrepresentation env]
            using hform.1.2.2 env
        · simpa only [alloc.vec.Vec.deref, Slice.from_val] using hform.1
    · rw [ite_eq_right hlt, spec_ok]
      have hend : index.val = predicates.val.length := by
        have : ¬index.val < predicates.val.length := by simpa [Slice.len] using hlt
        omega
      exact ⟨rfl, rfl, rfl, by simpa only [hend, List.take_length] using hbefore⟩
  · simp

def SourceSupport (program : policy_invariant.InvariantProgram)
    (witness : policy_invariant.InvariantWitness) (source : policy_invariant.InvariantEvent)
    (env : Std.Usize → ℚ) : Prop :=
  ConstraintsHold program.state.val program.premises.val env ∧
    ConstraintsHold program.state.val (invariantList program witness) env ∧ SourceConditions source env

def UnequalSupport (schema : policy_map.MapSchema) (accesses : List policy_map.MapAccess)
    (predicates : List Expression) (selected : opt.Opt Std.Usize) (env : Std.Usize → ℚ) : Prop :=
  match selected with
  | .None => (∀ access ∈ accesses, templateKey schema env ≠ keyValues access.key.val env) ∧
      ExpressionsHold predicates env
  | .Some _ => True

/-- Exact source-constructor lineage for the optional unequal-cell support. -/
def EventPremiseTail (schema : policy_map.MapSchema) (accesses : Slice policy_map.MapAccess)
    (predicates : Slice Expression) (state : alloc.vec.Vec Std.Usize)
    (selected : opt.Opt Std.Usize)
    (lookupPremises premises : alloc.vec.Vec policy_invariant.StateConstraint) : Prop :=
  match selected with
  | .Some _ => premises = lookupPremises
  | .None => ∃ unequal unequalPremises,
      policy_map.map_unequal_constraints schema accesses = ok (.Some unequal) ∧
      policy_map.append_predicates state.deref lookupPremises unequal.deref = ok unequalPremises ∧
      policy_map.append_predicates state.deref unequalPremises predicates = ok premises

def EventPremiseOrigin (program : policy_invariant.InvariantProgram)
    (witness : policy_invariant.InvariantWitness) (source : policy_invariant.InvariantEvent)
    (schema : policy_map.MapSchema) (accesses : Slice policy_map.MapAccess) (predicates : Slice Expression)
    (state : alloc.vec.Vec Std.Usize) (selected : opt.Opt Std.Usize)
    (premises : alloc.vec.Vec policy_invariant.StateConstraint) : Prop :=
  ∃ (event : Std.Usize) (hevent : event.val < program.events.val.length),
    ∃ original lifted lookups lookupPremises,
    program.events.val[event.val]'hevent = source ∧
    policy_invariant.event_claims program witness event = ok (.Some original) ∧
    policy_map.lift_constraints program.state.len state.len original.premises.deref = ok (.Some lifted) ∧
    policy_map.map_lookup_constraints program schema accesses predicates = ok (.Some lookups) ∧
    policy_map.append_predicates state.deref lifted lookups.deref = ok lookupPremises ∧
    EventPremiseTail schema accesses predicates state selected lookupPremises premises

structure EventGroupEstablished (program : policy_invariant.InvariantProgram)
    (witness : policy_invariant.InvariantWitness) (source : policy_invariant.InvariantEvent)
    (hwf : TransitionWF source.transition) (schema : policy_map.MapSchema)
    (accesses : Slice policy_map.MapAccess) (predicates : Slice Expression)
    (selected : opt.Opt Std.Usize) (group : policy_map.MapClaimGroup) : Prop where
  state : ClaimStateEstablished program schema accesses group.state
  bounds : group.claims.bounds = program.bounds
  scope : ExpressionIndependent (schema.key.val ++ schema.values.val) source.transition.elapsed ∧
    ∀ expression ∈ source.transition.constraints.val,
      ExpressionIndependent (schema.key.val ++ schema.values.val) expression
  target_count : group.claims.targets.val.length = predicates.val.length
  premises : ∀ env, SourceSupport program witness source env →
    LookupConditions program schema accesses.val predicates.val env →
    UnequalSupport schema accesses.val predicates.val selected env →
    ConstraintsHold group.state.val group.claims.premises.val env
  targets : ∀ env, ConstraintsHold group.state.val group.claims.targets.val env ↔
    ExpressionsHold predicates.val (eventEnvironment program.dimension source hwf schema accesses.val selected env)
  target_rows : List.Forall₂ (TargetRow group.state.val program source hwf schema accesses.val selected)
    predicates.val group.claims.targets.val
  premise_origin : EventPremiseOrigin program witness source schema accesses predicates group.state selected
    group.claims.premises

/-- Every quantity here is a count or a cost of original syntax, including native keys,
posting paths and proposed predicates. No field limits a financial value or supplies a
semantic property of a generated claim. -/
structure MapEventSourceStorage (program : policy_invariant.InvariantProgram)
    (witness : policy_invariant.InvariantWitness) (source : policy_invariant.InvariantEvent)
    (proofs : Slice policy_invariant.ImplicationProof) (schema : policy_map.MapSchema)
    (accesses : Slice policy_map.MapAccess) (mapPredicates : Slice Expression)
    (selected : opt.Opt Std.Usize) (B C D : Nat) : Prop extends
    EventSourceStorage program witness source proofs B C where
  access_representation : ∀ access ∈ accesses.val, AccessRepresentation access
  predicate_representation : InputsWF mapPredicates.val
  access_length : accesses.val.length < Usize.max
  predicate_length : mapPredicates.val.length < Usize.max
  layout_length : (mapLayout program.state.val schema accesses.val).length < Usize.max
  alias_cost : AliasSourceCost 0 D accesses.val
  lookup_cost : ∀ access ∈ accesses.val, ∀ predicate ∈ mapPredicates.val,
    lookupPredicateCost 0 access predicate ≤ D
  unequal_cost : ∀ access ∈ accesses.val,
    keyComparisonCost 0 (schema.key.val.map amount.ScalarExpr.Input) access.key.val schema.key.val.length + 1 ≤ D
  predicate_cost : ∀ predicate ∈ mapPredicates.val, expressionCost 0 predicate ≤ D
  event_predicate_cost : ∀ predicate ∈ mapPredicates.val,
    eventPredicateCost 0 source accesses.val selected predicate ≤ D
  form_capacity : 2 * (D + 1) + 4 < Usize.max
  map_premise_capacity : eventPremiseCount program witness source +
    (aliasCount accesses.val accesses.val.length + accesses.val.length * mapPredicates.val.length) +
    accesses.val.length + mapPredicates.val.length < Usize.max

theorem unequal_rows_cost (schema : policy_map.MapSchema) (B C : Nat)
    (accesses : List policy_map.MapAccess) (expressions : List Expression)
    (rows : List.Forall₂ (UnequalRow schema B) accesses expressions)
    (hcost : ∀ access ∈ accesses,
      keyComparisonCost B (schema.key.val.map amount.ScalarExpr.Input) access.key.val schema.key.val.length + 1 ≤ C) :
    ExpressionCosts B C expressions := by
  induction rows with
  | nil => simp [ExpressionCosts]
  | @cons access expression accesses expressions hhead _ ih =>
    intro value hmem
    rcases List.mem_cons.mp hmem with rfl | hm
    · exact le_trans hhead.2 (hcost _ (by simp))
    · exact ih (fun access ha => hcost access (by simp [ha])) value hm

theorem map_event_claims_spec (program : policy_invariant.InvariantProgram)
    (witness : policy_invariant.InvariantWitness) (event : Std.Usize)
    (hevent : event.val < program.events.val.length)
    (hwf : TransitionWF (program.events.val[event.val]'hevent).transition)
    (hm : ∀ cash ∈ (program.events.val[event.val]'hevent).cash.val,
      InputsWF (alloc.vec.Vec.deref cash.required).val)
    (proofs : Slice policy_invariant.ImplicationProof) (schema : policy_map.MapSchema)
    (accesses : Slice policy_map.MapAccess) (predicates : Slice Expression)
    (selected : opt.Opt Std.Usize) (B C D : Nat)
    (hr : MapEventSourceStorage program witness (program.events.val[event.val]'hevent)
      proofs schema accesses predicates selected B C D) :
    policy_map.map_event_claims program witness schema accesses predicates event selected
      ⦃ result => match result with
        | .None => True
        | .Some group => EventGroupEstablished program witness (program.events.val[event.val]'hevent)
            hwf schema accesses predicates selected group ⦄ := by
  have hlength : program.state.val.length + schema.key.val.length + schema.values.val.length +
      (lookupCoordinates accesses.val).length < Usize.max := by
    simpa only [mapLayout, List.length_append] using hr.layout_length
  have htemplate : (templateCoordinates program schema).length < Usize.max := by
    simp only [templateCoordinates, List.length_append]
    omega
  have hkeys : ∀ access ∈ accesses.val, InputsWF access.key.val :=
    fun access ha => (hr.access_representation access ha).1
  have hlookupcount : aliasCount accesses.val accesses.val.length +
      accesses.val.length * predicates.val.length < Usize.max := by
    have := hr.map_premise_capacity
    omega
  have form_capacity (expression : Expression) (hc : expressionCost 0 expression ≤ D) :
      2 * (formLimbCap expression + 1) + 4 < Usize.max := by
    have := form_limb_cap_le_cost expression 0
    have := hr.form_capacity
    omega
  unfold policy_map.map_event_claims
  apply WP.spec_bind (map_event_scope_valid_spec program schema event hevent (by omega) (by
    have := hr.premise_length
    simp only [eventPremiseCount] at this
    omega))
  intro scopeValid hscope
  cases scopeValid with
  | false => simp
  | true =>
    simp only [↓reduceIte]
    apply WP.spec_bind (claim_state_spec program schema accesses hr.access_length hr.layout_length
      hr.initial_length (by have := hr.premise_length; simp only [eventPremiseCount] at this; omega))
    intro stateResult hstate
    cases stateResult with
    | None => simp
    | Some state =>
      change ClaimStateEstablished program schema accesses state at hstate
      have state_layout : state.val = mapLayout program.state.val schema accesses.val := by
        simpa only [alloc.vec.Vec.deref, Slice.from_val] using hstate.coordinates.layout
      have state_length : state.val.length < Usize.max := by simpa only [state_layout] using hr.layout_length
      have shapes := hstate.coordinates.access_shapes
      apply WP.spec_bind (spec_with_eq _ _ (conjoin_spec (policy_invariant.event_claims program witness event) _ _
        (event_claims_spec program witness event hevent _ rfl hwf hm B
          (event_source_resources program witness _ proofs B C hr.toEventSourceStorage))
        (event_claims_storage_and_count_spec program witness event hevent _ rfl hwf hm
          proofs B C hr.toEventSourceStorage)))
      intro originalResult ⟨horiginalRun, horiginal⟩
      cases originalResult with
      | None => simp
      | Some original =>
        obtain ⟨invariants, hinvariants, hbounds, hpremises, _⟩ := horiginal.1
        have hinvariantList : invariants.val = invariantList program witness := hinvariants.2.2.2.2.2.1
        have original_count := horiginal.2.2
        apply WP.spec_bind (spec_with_eq _ _ (lift_constraints_spec (alloc.vec.Vec.len program.state)
          (alloc.vec.Vec.len state) (alloc.vec.Vec.deref original.premises)
          (by simpa [alloc.vec.Vec.len] using state_length)
          (by simpa [alloc.vec.Vec.deref, original_count] using hr.premise_length)))
        intro liftedResult ⟨hliftedRun, hlifted⟩
        cases liftedResult with
        | None => simp
        | Some lifted =>
          have lift_count : lifted.val.length = eventPremiseCount program witness (program.events.val[event.val]'hevent) := by
            have h := hlifted.2.length_eq
            simpa only [alloc.vec.Vec.deref, Slice.from_val, original_count] using h.symm
          have lift_support : ∀ env, SourceSupport program witness (program.events.val[event.val]'hevent) env →
              ConstraintsHold state.val lifted.val env := by
            intro env hs
            have hrows : List.Forall₂ (LiftedConstraint program.state.val.length
                (program.state.val ++ (schema.key.val ++ schema.values.val ++ lookupCoordinates accesses.val)).length)
                original.premises.val lifted.val := by
              simpa [alloc.vec.Vec.len, alloc.vec.Vec.deref, Slice.from_val, state_layout,
                mapLayout, List.append_assoc] using hlifted.2
            have horig : ConstraintsHold program.state.val original.premises.val env :=
              (hpremises env).mpr (by simpa only [SourceSupport, hinvariantList] using hs)
            have hl := (lifted_constraints_hold_iff program.state.val
              (schema.key.val ++ schema.values.val ++ lookupCoordinates accesses.val)
              original.premises.val lifted.val hrows env).mpr horig
            simpa only [state_layout, mapLayout, List.append_assoc] using hl
          apply WP.spec_bind (spec_with_eq _ _ (conjoin_spec (policy_map.map_lookup_constraints program schema accesses predicates) _ _
            (map_lookup_constraints_spec program schema accesses predicates hr.predicate_representation hkeys shapes
              hr.dimension htemplate hr.access_length hr.predicate_length hlookupcount)
            (map_lookup_cost_spec program schema accesses predicates 0 D hr.predicate_representation hkeys shapes
              hr.dimension htemplate hr.access_length hr.predicate_length hlookupcount hr.alias_cost hr.lookup_cost)))
          intro lookupResult ⟨hlookupsRun, hlookups⟩
          cases lookupResult with
          | None => simp
          | Some lookups =>
            have lookup_length := hlookups.1.1
            apply WP.spec_bind (spec_with_eq _ _ (append_predicates_spec (alloc.vec.Vec.deref state) lifted (alloc.vec.Vec.deref lookups)
              (by simpa [alloc.vec.Vec.deref] using state_length)
              (by simp only [alloc.vec.Vec.deref, Slice.from_val, lift_count, lookup_length]
                  have := hr.map_premise_capacity; omega)
              (by simpa [alloc.vec.Vec.deref] using hlookups.1.2.1)
              (by intro expression hmem; exact form_capacity expression (hlookups.2 expression (by simpa [alloc.vec.Vec.deref] using hmem)))))
            intro lookupPremises ⟨hlookupPremisesRun, hlookupPremises⟩
            simp only [alloc.vec.Vec.deref, Slice.from_val] at hlookupPremises
            have lookup_support : ∀ env, SourceSupport program witness (program.events.val[event.val]'hevent) env →
                LookupConditions program schema accesses.val predicates.val env →
                ConstraintsHold state.val lookupPremises.val env := by
              intro env hs hl
              exact (hlookupPremises.2 env).mpr ⟨lift_support env hs, hlookups.1.2.2 env hl⟩
            have finish (premises : alloc.vec.Vec policy_invariant.StateConstraint)
                (horigin : EventPremiseOrigin program witness (program.events.val[event.val]'hevent)
                  schema accesses predicates state selected premises)
                (hsupport : ∀ env, SourceSupport program witness (program.events.val[event.val]'hevent) env →
                  LookupConditions program schema accesses.val predicates.val env →
                  UnequalSupport schema accesses.val predicates.val selected env →
                  ConstraintsHold state.val premises.val env) :
                policy_map.map_event_claims_loop0 program.dimension program.state program.initial program.bounds
                  program.premises program.events program.wealth schema accesses predicates event selected state
                  original.bounds premises (alloc.vec.Vec.new policy_invariant.StateConstraint) 0#usize
                  ⦃ result => match result with
                    | .None => True
                    | .Some group => EventGroupEstablished program witness (program.events.val[event.val]'hevent)
                        hwf schema accesses predicates selected group ⦄ := by
              apply spec_mono (map_event_targets_spec program event hevent hwf schema accesses selected predicates
                state original.bounds premises hr.predicate_representation hr.access_representation hr.dimension
                hr.access_length hr.layout_length state_length hr.predicate_length hr.updated_length
                (fun path hp => by have := hr.posting_length path hp; omega)
                (by intro predicate hp; have := hr.event_predicate_cost predicate hp; have := hr.form_capacity; omega))
              intro result hresult
              cases result with
              | None => trivial
              | Some group =>
                refine ⟨?_, ?_, hscope rfl, hresult.2.2.2.length_eq.symm, ?_, ?_, ?_, ?_⟩
                · simpa only [hresult.1] using hstate
                · exact hresult.2.1.trans hbounds
                · simpa only [hresult.1, hresult.2.2.1] using hsupport
                · intro env
                  simpa only [hresult.1] using target_rows_hold_iff state.val program _ hwf schema
                    accesses.val selected predicates.val group.claims.targets.val hresult.2.2.2 env
                · simpa only [hresult.1] using hresult.2.2.2
                · simpa only [hresult.1, hresult.2.2.1] using horigin
            cases selected with
            | Some index =>
              simp only [ok_bind, Bool.false_eq_true, ↓reduceIte]
              have loop_equal : policy_map.map_event_claims_loop1 = policy_map.map_event_claims_loop0 := rfl
              rw [loop_equal]
              exact finish lookupPremises
                ⟨event, hevent, original, lifted, lookups, lookupPremises, rfl,
                  horiginalRun, hliftedRun, hlookupsRun, hlookupPremisesRun, rfl⟩
                (fun env hs hl _ => lookup_support env hs hl)
            | None =>
              simp only [ok_bind, ↓reduceIte]
              apply WP.spec_bind (spec_with_eq _ _ (map_unequal_constraints_spec schema accesses 0 hkeys (by omega) hr.access_length))
              intro unequalResult ⟨hunequalRun, hunequal⟩
              cases unequalResult with
              | None => simp
              | Some unequal =>
                have unequal_length : unequal.val.length = accesses.val.length := hunequal.length_eq.symm
                have unequal_cost := unequal_rows_cost schema 0 D accesses.val unequal.val hunequal hr.unequal_cost
                apply WP.spec_bind (spec_with_eq _ _ (append_predicates_spec (alloc.vec.Vec.deref state) lookupPremises
                  (alloc.vec.Vec.deref unequal) (by simpa [alloc.vec.Vec.deref] using state_length)
                  (by simp only [alloc.vec.Vec.deref, Slice.from_val, hlookupPremises.1, lift_count, lookup_length, unequal_length]
                      have := hr.map_premise_capacity; omega)
                  (by simpa [alloc.vec.Vec.deref] using unequal_rows_wf schema 0 accesses.val unequal.val hunequal)
                  (by intro expression hmem; exact form_capacity expression (unequal_cost expression (by simpa [alloc.vec.Vec.deref] using hmem)))))
                intro unequalPremises ⟨hunequalPremisesRun, hunequalPremises⟩
                simp only [alloc.vec.Vec.deref, Slice.from_val] at hunequalPremises
                apply WP.spec_bind (spec_with_eq _ _ (append_predicates_spec (alloc.vec.Vec.deref state) unequalPremises predicates
                  (by simpa [alloc.vec.Vec.deref] using state_length)
                  (by simp only [hunequalPremises.1, hlookupPremises.1,
                        lift_count, lookup_length, unequal_length]
                      exact hr.map_premise_capacity)
                  hr.predicate_representation (fun expression hm => form_capacity expression (hr.predicate_cost expression hm))))
                intro premises ⟨hpRun, hp⟩
                simp only [alloc.vec.Vec.deref, Slice.from_val] at hp
                apply finish premises
                  ⟨event, hevent, original, lifted, lookups, lookupPremises, rfl,
                    horiginalRun, hliftedRun, hlookupsRun, hlookupPremisesRun,
                    unequal, unequalPremises, hunequalRun, hunequalPremisesRun, hpRun⟩
                intro env hs hl hu
                apply (hp.2 env).mpr
                refine ⟨(hunequalPremises.2 env).mpr ⟨lookup_support env hs hl, ?_⟩, hu.2⟩
                exact (unequal_rows_hold_iff schema 0 accesses.val unequal.val hunequal env).mpr hu.1

end SemArb.Realization.PolicyMapEventClaims
