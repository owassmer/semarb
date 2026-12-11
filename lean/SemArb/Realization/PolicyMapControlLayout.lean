import SemArb.Realization.PolicyMapGlobalResources

/-! Source conditions retain their original contiguous premise range. Native lookup and
aggregate support is appended after that range; its validity never assumes those conditions. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000

namespace SemArb.Realization.PolicyMapControlLayout

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.PolicyOperator
open SemArb.Realization.PolicyInvariant SemArb.Realization.PolicyInvariantProgram
open SemArb.Realization.PolicyEvent SemArb.Realization.PolicyTransition
open SemArb.Realization.PolicyEventClaims SemArb.Realization.PolicySourceConstraints
open SemArb.Realization.PolicyState SemArb.Realization.PolicyProgram
open SemArb.Realization.PolicyMapSupport SemArb.Realization.PolicyMapGlobalResources
open SemArb.Realization.PolicyProgramResources SemArb.Realization.PolicyProgramVerification
open SemArb.Realization.PolicyMapLookup SemArb.Realization.PolicyMapProgramClaims
open SemArb.Realization.PolicyStateCost

private theorem bind_pair_spec {A B C : Type} {command : Result (A × B)}
    {next : A → B → Result C} {before : A × B → Prop} {after : C → Prop}
    (hcommand : command ⦃ before ⦄) (hnext : ∀ a b, before (a, b) → next a b ⦃ after ⦄) :
    (do let (a, b) ← command; next a b) ⦃ after ⦄ :=
  WP.spec_bind hcommand (fun ⟨a, b⟩ hab => hnext a b hab)

def sourceStart (program : policy_invariant.InvariantProgram)
    (witness : policy_invariant.InvariantWitness) : Nat :=
  program.premises.val.length + witness.invariants.val.length + 1

def EventPremisesLayout (program : policy_invariant.InvariantProgram)
    (witness : policy_invariant.InvariantWitness) (event : policy_invariant.InvariantEvent)
    (B : Nat) : opt.Opt policy_invariant.InvariantClaimGroup → Prop
  | .None => True
  | .Some group => ∃ conditions : alloc.vec.Vec policy_invariant.StateConstraint,
      SourceForms program.dimension program.state.val event.transition.constraints.val B
        event.transition.constraints.val.length conditions ∧
      group.premises.val = program.premises.val ++ invariantList program witness ++ conditions.val

theorem event_claims_layout_spec (program : policy_invariant.InvariantProgram)
    (witness : policy_invariant.InvariantWitness) (index : Std.Usize)
    (hi : index.val < program.events.val.length) (event : policy_invariant.InvariantEvent)
    (hevent : program.events.val[index.val]'hi = event) (hwf : TransitionWF event.transition)
    (hm : ∀ cash ∈ event.cash.val, InputsWF (alloc.vec.Vec.deref cash.required).val)
    (B : Nat) (hr : EventSourceResources program witness event B) :
    policy_invariant.event_claims program witness index ⦃ result =>
      EventPremisesLayout program witness event B result ⦄ := by
  unfold policy_invariant.event_claims
  have hinside : ¬index >= alloc.vec.Vec.len program.events := by
    simpa [alloc.vec.Vec.len] using not_le.mpr hi
  rw [ite_eq_right hinside]
  apply WP.spec_bind (invariant_constraints_spec program witness hr.floor hr.state_length
    hr.invariant_length hr.initial_length)
  intro invariants hinvariants
  cases invariants with
  | None => simp [EventPremisesLayout]
  | Some invariants =>
    rw [alloc.vec.Vec.index_slice_index,
      eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec program.events index hi), hevent]
    simp only [ok_bind]
    apply WP.spec_bind (state_indices_valid_spec program.dimension (alloc.vec.Vec.deref event.updated)
      (by simpa [alloc.vec.Vec.deref] using hr.updated_length))
    intro updatedValid hupdatedValid
    cases updatedValid with
    | false => simp [EventPremisesLayout]
    | true =>
      simp only [↓reduceIte]
      by_cases hbadShape : alloc.vec.Vec.len event.transition.coordinates != alloc.vec.Vec.len event.updated
      · simp [hbadShape, EventPremisesLayout]
      · rw [ite_eq_right hbadShape]
        apply WP.spec_bind (transition_constraint_spec program.dimension (alloc.vec.Vec.deref program.state)
          (alloc.vec.Vec.deref event.updated) event.transition hwf program.wealth B hr.wealth hr.dimension
          (by simpa [alloc.vec.Vec.deref] using hr.state_length)
          (by simpa [alloc.vec.Vec.deref] using hr.updated_length)
          (fun path hp => by have := hr.posting_length path hp; omega))
        intro nextWealth hnextWealth
        cases nextWealth with
        | None => simp [EventPremisesLayout]
        | Some nextWealth =>
          have hinvariantList : invariants.val = invariantList program witness := hinvariants.2.2.2.2.2.1
          have hilength : invariants.val.length = witness.invariants.val.length + 1 := by
            simp [hinvariantList, invariantList]
          have hirs : ∀ constraint ∈ invariants.val, ConstraintResources constraint B := by
            simpa only [hinvariantList] using hr.predicates
          rw [vector_clone_eq policy_invariant.StateConstraint.Insts.CoreCloneClone program.premises
            (fun constraint _ => constraint_clone_eq constraint)]
          simp only [ok_bind]
          apply WP.spec_bind (append_constraints_spec program.premises (alloc.vec.Vec.deref invariants)
            (by simpa [alloc.vec.Vec.deref, hilength] using
              (show program.premises.val.length + invariants.val.length < Usize.max from by
                have := hr.premise_capacity; omega)))
          intro premises hpremises
          apply WP.spec_bind (transition_constraints_spec program.dimension (alloc.vec.Vec.deref program.state)
            event.transition B hr.source_conditions (by simpa [alloc.vec.Vec.deref] using hr.state_length)
            (by have := hr.premise_capacity; omega) hr.condition_capacity)
          intro conditions hconditions
          cases conditions with
          | None => simp [EventPremisesLayout]
          | Some conditions =>
            have hclength : conditions.val.length = event.transition.constraints.val.length := hconditions.2.1
            have hplen : premises.val.length = program.premises.val.length + invariants.val.length := by
              simp [hpremises, alloc.vec.Vec.deref]
            apply WP.spec_bind (append_constraints_spec premises (alloc.vec.Vec.deref conditions)
              (by simp only [alloc.vec.Vec.deref, Slice.from_val]; rw [hplen, hilength, hclength];
                  exact hr.premise_capacity))
            intro allPremises hallPremises
            apply bind_pair_spec (event_successor_targets_spec program.dimension program.state event hwf
              invariants B hirs hr.dimension hr.state_length hr.updated_length
              (by rw [hilength]; exact hr.invariant_length)
              (fun path hp => by have := hr.posting_length path hp; omega))
            intro targets valid htargets
            dsimp only at htargets
            apply bind_pair_spec (event_cash_targets_spec program.state event hwf hm targets valid
              (by
                intro hv
                have htargetlen := (htargets hv).1
                rw [hilength] at htargetlen
                have := hr.target_capacity
                omega)
              hr.state_length hr.updated_length hr.cash_length hr.posting_length)
            intro allTargets allValid hallTargets
            dsimp only at hallTargets
            cases allValid with
            | false => simp [EventPremisesLayout]
            | true =>
              simp only [↓reduceIte]
              rw [vector_clone_eq (opt.Opt.Insts.CoreCloneClone policy_interval.ScalarInterval.Insts.CoreCloneClone)
                program.bounds (fun bound _ => bound_clone_eq bound)]
              simp only [ok_bind, spec_ok, EventPremisesLayout]
              refine ⟨conditions, ?_, ?_⟩
              · simpa only [alloc.vec.Vec.deref, Slice.from_val] using hconditions.2
              · simp only [hallPremises, hpremises, alloc.vec.Vec.deref, Slice.from_val,
                  hinvariantList, List.append_assoc]


/-- Appended facts can be used without assuming any original premise. The value-list equality
preserves order as well as the independent meaning of every newly appended form. -/
theorem appended_suffix_holds (original output : policy_map.MapClaimGroup)
    (expressions : List Expression) (appended : AppendedExpressions original expressions output) :
    ∃ suffix : List policy_invariant.StateConstraint,
      output.claims.premises.val = original.claims.premises.val ++ suffix ∧
      ∀ env, ExpressionsHold expressions env → ConstraintsHold original.state.val suffix env := by
  obtain ⟨suffix, hprefix, hvalues⟩ := appended.layout
  refine ⟨suffix, hprefix, ?_⟩
  intro env hexpressions form hform
  have hvalue : constraintValue original.state.val form env ∈
      suffix.map (fun form => constraintValue original.state.val form env) :=
    List.mem_map.mpr ⟨form, hform, rfl⟩
  rw [hvalues env] at hvalue
  obtain ⟨expression, hmember, hequal⟩ := List.mem_map.mp hvalue
  rw [← hequal]
  exact hexpressions expression hmember

def LookupSuffix (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (native : policy_map_program.MapEvent) (original output : policy_map.MapClaimGroup) : Prop :=
  output.state = original.state ∧ ∃ suffix : List policy_invariant.StateConstraint,
    output.claims.premises.val = original.claims.premises.val ++ suffix ∧
    ∀ env, JointLookupConditions program maps witness native env →
      ConstraintsHold original.state.val suffix env

theorem map_support_suffix (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (native : policy_map_program.MapEvent) (original output : policy_map.MapClaimGroup) (D : Nat)
    (hsource : ∀ (index : Nat) (hi : index < maps.maps.val.length),
      LookupSourceStorage program (maps.maps.val[index]'hi).schema
        (accessesAt native index) (predicatesAt witness index) D)
    (hcapacity : ∀ (index : Nat) (_hi : index < maps.maps.val.length),
      lookupCount (accessesAt native index).val (predicatesAt witness index).val < Usize.max)
    (origin : MapSupportOrigin program maps witness native original output) :
    LookupSuffix program maps witness native original output := by
  induction origin with
  | start => exact ⟨rfl, [], by simp, by simp [ConstraintsHold]⟩
  | @append before after index hi expressions previous lookup executed appended ih =>
    obtain ⟨hstate, earlier, hprefix, hprefixHold⟩ := ih
    obtain ⟨suffix, hsuffix, hsuffixHold⟩ := appended_suffix_holds before after expressions.val appended
    have hr := hsource index hi
    have hlookup := map_lookup_constraints_spec program (maps.maps.val[index]'hi).schema
      (accessesAt native index) (predicatesAt witness index) hr.predicate_representation hr.keys
      hr.shapes hr.dimension hr.template_length hr.access_length hr.predicate_length
      (hcapacity index hi)
    rw [lookup, spec_ok] at hlookup
    refine ⟨appended.state.trans hstate, earlier ++ suffix, ?_, ?_⟩
    · simp only [hsuffix, hprefix, List.append_assoc]
    · intro env hnative
      rw [constraints_hold_append]
      refine ⟨hprefixHold env hnative, ?_⟩
      have hhold := hsuffixHold env (hlookup.2.2 env (hnative index hi))
      simpa only [hstate] using hhold

def GlobalEventPremisesLayout (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (source : policy_invariant.InvariantEvent) (native : policy_map_program.MapEvent)
    (B : Nat) (group : policy_map.MapClaimGroup) : Prop :=
  group.state = program.state ∧
  ∃ (conditions : alloc.vec.Vec policy_invariant.StateConstraint)
    (suffix : List policy_invariant.StateConstraint),
    SourceForms program.dimension program.state.val source.transition.constraints.val B
      source.transition.constraints.val.length conditions ∧
    group.claims.premises.val = program.premises.val ++ invariantList program witness.global ++
      conditions.val ++ suffix ∧
    ∀ env, JointLookupConditions program maps witness native env →
      ConstraintsHold program.state.val suffix env

/-- The actual global constructor has an ordered original source range, followed only by
native lookup facts. Their positivity does not depend on the source conditions in that range. -/
theorem map_global_event_layout_spec (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (event : Std.Usize) (hevent : event.val < program.events.val.length)
    (hmapEvent : event.val < maps.events.val.length) (B C D L : Nat)
    (hr : GlobalEventBudget program maps witness (program.events.val[event.val]'hevent)
      (maps.events.val[event.val]'hmapEvent) B C D L) :
    policy_map_program.map_global_event_claims program maps witness event ⦃ result => match result with
      | .None => True
      | .Some group => GlobalEventPremisesLayout program maps witness
          (program.events.val[event.val]'hevent) (maps.events.val[event.val]'hmapEvent) B group ⦄ := by
  unfold policy_map_program.map_global_event_claims
  apply WP.spec_bind (conjoin_spec _ _ _
    (event_claims_layout_spec program witness.global event hevent _ rfl hr.transition hr.maintenance B
      (event_source_resources program witness.global _ witness.global.proofs.deref B C hr.original))
    (event_claims_storage_and_count_spec program witness.global event hevent _ rfl hr.transition
      hr.maintenance witness.global.proofs.deref B C hr.original))
  intro originalResult horiginal
  cases originalResult with
  | None => simp
  | Some original =>
    obtain ⟨conditions, hconditions, hsourceList⟩ := horiginal.1
    simp only [global_group_eq, ok_bind]
    apply bind_pair_spec (append_map_support_spec program maps witness event hmapEvent .None
      ⟨program.state, original⟩ L D hr.support.map_length hr.original.state_length
      hr.support.access_shape hr.support.predicate_shape hr.support.lookups hr.support.lookup_count
      (by simpa only [horiginal.2.2] using hr.support.group.premise_length))
    intro valid group hgroup
    cases valid with
    | false => simp
    | true =>
      simp only [↓reduceIte, spec_ok]
      have hsuffix := map_support_suffix program maps witness (maps.events.val[event.val]'hmapEvent)
        ⟨program.state, original⟩ group D hr.support.lookups (by
          intro index hi
          have hcount := hr.support.lookup_count index hi
          have hmul : L ≤ maps.maps.val.length * L := by
            have hpositive : 1 ≤ maps.maps.val.length := by omega
            simpa only [Nat.one_mul] using Nat.mul_le_mul_right L hpositive
          have hmax := hr.support.group.premise_length
          exact lt_of_le_of_lt hcount (by omega)) hgroup.2.origin
      obtain ⟨hstate, suffix, hprefix, hholds⟩ := hsuffix
      refine ⟨hstate, conditions, suffix, hconditions, ?_, hholds⟩
      simpa only [hsourceList, List.append_assoc] using hprefix


theorem source_prefix_length (program : policy_invariant.InvariantProgram)
    (witness : policy_invariant.InvariantWitness) :
    (program.premises.val ++ invariantList program witness).length = sourceStart program witness := by
  simp [invariantList, sourceStart, Nat.add_assoc]

theorem formAt_append_left (left right : List policy_invariant.StateConstraint)
    (index : Nat) (hi : index < left.length) :
    formAt (left ++ right) index = formAt left index := by
  unfold formAt
  rw [List.getD_append _ _ _ _ hi]

theorem formAt_append_right (left right : List policy_invariant.StateConstraint) (index : Nat) :
    formAt (left ++ right) (left.length + index) = formAt right index := by
  unfold formAt
  rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]

theorem constraint_nonnegative_at (state : List Std.Usize)
    (forms : List policy_invariant.StateConstraint) (env : Std.Usize → ℚ)
    (hforms : ConstraintsHold state forms env) (index : Nat) (hi : index < forms.length) :
    0 ≤ constraintValue state (formAt forms index) env := by
  simpa only [formAt, List.getD_eq_getElem _ _ hi] using
    hforms (forms[index]'hi) (List.getElem_mem hi)

/-- Every original source condition remains at its exact native index. -/
theorem original_condition_value (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (source : policy_invariant.InvariantEvent) (native : policy_map_program.MapEvent)
    (B : Nat) (group : policy_map.MapClaimGroup)
    (layout : GlobalEventPremisesLayout program maps witness source native B group)
    (index : Nat) (hi : index < source.transition.constraints.val.length) (env : Std.Usize → ℚ) :
    constraintValue program.state.val
        (formAt group.claims.premises.val (sourceStart program witness.global + index)) env =
      expressionValue (sourceAt source.transition.constraints.val index) env := by
  obtain ⟨_, conditions, suffix, hconditions, hlist, _⟩ := layout
  have hpremises : group.claims.premises.val =
      (program.premises.val ++ invariantList program witness.global) ++ (conditions.val ++ suffix) := by
    simpa only [List.append_assoc] using hlist
  have hiForms : index < conditions.val.length := by rw [hconditions.1]; exact hi
  rw [hpremises, ← source_prefix_length program witness.global,
    formAt_append_right, formAt_append_left _ _ _ hiForms]
  exact (hconditions.2 index hi).2.1.2.2 env

/-- Outside the original source range, each premise follows from the original base state,
current invariant and actual native lookups. No source condition is a premise of this theorem. -/
theorem other_premise_nonnegative (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (source : policy_invariant.InvariantEvent) (native : policy_map_program.MapEvent)
    (B : Nat) (group : policy_map.MapClaimGroup)
    (layout : GlobalEventPremisesLayout program maps witness source native B group)
    (env : Std.Usize → ℚ)
    (hbase : ConstraintsHold program.state.val program.premises.val env)
    (hinvariant : ConstraintsHold program.state.val (invariantList program witness.global) env)
    (hlookup : JointLookupConditions program maps witness native env)
    (index : Nat) (hi : index < group.claims.premises.val.length)
    (outside : index < sourceStart program witness.global ∨
      sourceStart program witness.global + source.transition.constraints.val.length ≤ index) :
    0 ≤ constraintValue program.state.val (formAt group.claims.premises.val index) env := by
  obtain ⟨_, conditions, suffix, hconditions, hlist, hsuffix⟩ := layout
  let base := program.premises.val ++ invariantList program witness.global
  have hbaseLength : base.length = sourceStart program witness.global := source_prefix_length _ _
  have hconditionLength := hconditions.1
  have hpremises : group.claims.premises.val = base ++ (conditions.val ++ suffix) := by
    simpa only [base, List.append_assoc] using hlist
  rcases outside with hbefore | hafter
  · have hibase : index < base.length := by omega
    rw [hpremises, formAt_append_left _ _ _ hibase]
    exact constraint_nonnegative_at program.state.val base env
      ((constraints_hold_append _ _ _ _).mpr ⟨hbase, hinvariant⟩) index hibase
  · have hprefix : (base ++ conditions.val).length =
        sourceStart program witness.global + source.transition.constraints.val.length := by
      simp only [List.length_append, hbaseLength, hconditionLength]
    have hfull : group.claims.premises.val = (base ++ conditions.val) ++ suffix := by
      simpa only [List.append_assoc] using hpremises
    have hlength := congrArg List.length hfull
    simp only [List.length_append] at hlength
    have hisuffix : index - (base ++ conditions.val).length < suffix.length := by
      simp only [List.length_append] at *
      omega
    have hform : formAt group.claims.premises.val index =
        formAt suffix (index - (base ++ conditions.val).length) := by
      calc
        _ = formAt ((base ++ conditions.val) ++ suffix)
            ((base ++ conditions.val).length + (index - (base ++ conditions.val).length)) := by
              rw [hfull]
              congr 1
              omega
        _ = _ := formAt_append_right _ _ _
    rw [hform]
    exact constraint_nonnegative_at program.state.val suffix env (hsuffix env hlookup) _ hisuffix

end SemArb.Realization.PolicyMapControlLayout
