import SemArb.Realization.PolicyMapEventClaims
import SemArb.Realization.PolicyMapProgramClaims

/-! Joint-map support consists of instances of the same invariant at native lookups.
It augments an implication group without modifying its source transition, global state,
bounds or targets. In particular it does not replace a conditional law. -/

set_option autoImplicit false
set_option maxHeartbeats 6000000

namespace SemArb.Realization.PolicyMapSupport

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.PolicyOperator
open SemArb.Realization.PolicyInvariant SemArb.Realization.PolicyInvariantProgram
open SemArb.Realization.PolicyProgram SemArb.Realization.PolicyProgramResources
open SemArb.Realization.PolicyProgramVerification
open SemArb.Realization.PolicyState SemArb.Realization.PolicyStateCost
open SemArb.Realization.PolicyMapCoordinates SemArb.Realization.PolicyMapSubstitution
open SemArb.Realization.PolicyMapClaims SemArb.Realization.PolicyMapSuccessor
open SemArb.Realization.PolicyMapAlias SemArb.Realization.PolicyMapLookup
open SemArb.Realization.PolicyMapStorage SemArb.Realization.PolicyMapEventClaims
open SemArb.Realization.PolicyMapProgramClaims

structure AppendedExpressions (original : policy_map.MapClaimGroup) (expressions : List Expression)
    (output : policy_map.MapClaimGroup) : Prop where
  state : output.state = original.state
  bounds : output.claims.bounds = original.claims.bounds
  targets : output.claims.targets = original.claims.targets
  count : output.claims.premises.val.length = original.claims.premises.val.length + expressions.length
  premises : ∀ env, ConstraintsHold original.state.val output.claims.premises.val env ↔
    ConstraintsHold original.state.val original.claims.premises.val env ∧ ExpressionsHold expressions env
  layout : ∃ suffix : List policy_invariant.StateConstraint,
    output.claims.premises.val = original.claims.premises.val ++ suffix ∧
    ∀ env, suffix.map (fun form => constraintValue original.state.val form env) =
      expressions.map (fun expression => expressionValue expression env)

theorem append_expressions_spec (group : policy_map.MapClaimGroup) (expressions : Slice Expression)
    (hstate : group.state.val.length < Usize.max)
    (hcapacity : group.claims.premises.val.length + expressions.val.length < Usize.max)
    (hwf : InputsWF expressions.val)
    (hform : ∀ expression ∈ expressions.val, 2 * (formLimbCap expression + 1) + 4 < Usize.max) :
    policy_map_program.append_expressions group expressions ⦃ AppendedExpressions group expressions.val ⦄ := by
  unfold policy_map_program.append_expressions policy_map_program.append_expressions_loop
  apply loop.spec_decr_nat
    (measure := fun s : policy_map.MapClaimGroup × Std.Usize => expressions.val.length - s.2.val)
    (inv := fun s : policy_map.MapClaimGroup × Std.Usize => s.2.val ≤ expressions.val.length ∧
      AppendedExpressions group (expressions.val.take s.2.val) s.1)
  · rintro ⟨current, index⟩ ⟨hile, hbefore⟩
    dsimp only at *
    unfold policy_map_program.append_expressions_loop.body
    by_cases hlt : index < Slice.len expressions
    · rw [ite_eq_left hlt]
      have hi : index.val < expressions.val.length := by simpa [Slice.len] using hlt
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec expressions index hi), ok_bind]
      apply WP.spec_bind (state_form_spec (alloc.vec.Vec.deref current.state) (expressions.val[index.val]'hi)
        (hwf _ (List.getElem_mem hi)) (by simpa [alloc.vec.Vec.deref, hbefore.state] using hstate)
        (hform _ (List.getElem_mem hi)))
      intro form hform
      apply WP.spec_bind (alloc.vec.Vec.push_spec current.claims.premises form (by
        have hc := hbefore.count
        simp only [List.length_take] at hc
        omega))
      intro premises hpremises
      apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
      intro index1 hindex1
      have hv : index1.val = index.val + 1 := by simpa using hindex1
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      refine ⟨hbefore.state, hbefore.bounds, hbefore.targets, ?_, ?_, ?_⟩
      · simp only [hpremises, List.length_append, List.length_cons, List.length_nil, hbefore.count,
          List.length_take, hv]
        omega
      · intro env
        rw [hpremises, constraints_hold_append, hbefore.premises env]
        have hlast : ConstraintsHold group.state.val [form] env ↔
            0 ≤ expressionValue (expressions.val[index.val]'hi) env := by
          simp only [ConstraintsHold, List.mem_singleton, forall_eq]
          simpa only [alloc.vec.Vec.deref, Slice.from_val, hbefore.state] using
            (show (0 ≤ constraintValue current.state.val form env ↔
              0 ≤ expressionValue (expressions.val[index.val]'hi) env) by
                rw [show constraintValue current.state.val form env =
                  expressionValue (expressions.val[index.val]'hi) env from by
                    simpa only [alloc.vec.Vec.deref, Slice.from_val] using hform.2.2 env])
        rw [hlast, hv, List.take_succ_eq_append_getElem hi, expressions_hold_append]
        simp only [ExpressionsHold, List.mem_singleton, forall_eq, and_assoc]
      · obtain ⟨suffix, hsuffix, hvalues⟩ := hbefore.layout
        refine ⟨suffix ++ [form], ?_, ?_⟩
        · simp only [hpremises, hsuffix, List.append_assoc]
        · intro env
          rw [List.map_append, hvalues env, hv, List.take_succ_eq_append_getElem hi, List.map_append]
          have hvalue : constraintValue group.state.val form env =
              expressionValue (expressions.val[index.val]'hi) env := by
            simpa only [alloc.vec.Vec.deref, Slice.from_val, hbefore.state] using hform.2.2 env
          simp only [List.map_cons, List.map_nil, hvalue]
    · rw [ite_eq_right hlt, spec_ok]
      have hend : index.val = expressions.val.length := by
        have : ¬index.val < expressions.val.length := by simpa [Slice.len] using hlt
        omega
      simpa only [hend, List.take_length] using hbefore
  · refine ⟨by simp, rfl, rfl, rfl, by simp, ?_, ?_⟩
    · intro env
      simp [ExpressionsHold]
    · exact ⟨[], by simp, by simp⟩

def lookupCount (accesses : List policy_map.MapAccess) (predicates : List Expression) : Nat :=
  aliasCount accesses accesses.length + accesses.length * predicates.length

structure LookupSourceStorage (program : policy_invariant.InvariantProgram) (schema : policy_map.MapSchema)
    (accesses : Slice policy_map.MapAccess) (predicates : Slice Expression) (D : Nat) : Prop where
  predicate_representation : InputsWF predicates.val
  keys : ∀ access ∈ accesses.val, InputsWF access.key.val
  shapes : ∀ access ∈ accesses.val, PolicyMapCoordinates.AccessShape schema.key schema.values access
  dimension : program.dimension.val < Usize.max
  template_length : (templateCoordinates program schema).length < Usize.max
  access_length : accesses.val.length < Usize.max
  predicate_length : predicates.val.length < Usize.max
  alias_cost : AliasSourceCost 0 D accesses.val
  lookup_cost : ∀ access ∈ accesses.val, ∀ predicate ∈ predicates.val, lookupPredicateCost 0 access predicate ≤ D
  form_capacity : 2 * (D + 1) + 4 < Usize.max

def predicatesAt (witness : policy_map_program.MapInvariantWitness) (index : Nat) : Slice Expression :=
  (witness.predicates.val.getD index (alloc.vec.Vec.new Expression)).deref

def accessesAt (source : policy_map_program.MapEvent) (index : Nat) : Slice policy_map.MapAccess :=
  (source.accesses.val.getD index (alloc.vec.Vec.new policy_map.MapAccess)).deref

def JointLookupConditions (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (source : policy_map_program.MapEvent) (env : Std.Usize → ℚ) : Prop :=
  ∀ (index : Nat) (hi : index < maps.maps.val.length),
    LookupConditions program (maps.maps.val[index]'hi).schema (accessesAt source index).val
      (predicatesAt witness index).val env

/-- Every added premise comes from an actual original native-map lookup and the
shared predicate normalizer. This lineage supplies storage without a second loop. -/
inductive MapSupportOrigin (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (source : policy_map_program.MapEvent) (original : policy_map.MapClaimGroup) :
    policy_map.MapClaimGroup → Prop
  | start : MapSupportOrigin program maps witness source original original
  | append (before after : policy_map.MapClaimGroup) (index : Nat) (hi : index < maps.maps.val.length)
      (expressions : alloc.vec.Vec Expression)
      (previous : MapSupportOrigin program maps witness source original before)
      (lookup : policy_map.map_lookup_constraints program (maps.maps.val[index]'hi).schema
        (accessesAt source index) (predicatesAt witness index) = ok (.Some expressions))
      (executed : policy_map_program.append_expressions before expressions.deref = ok after)
      (appended : AppendedExpressions before expressions.val after) :
      MapSupportOrigin program maps witness source original after

structure JointSupportEstablished (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (source : policy_map_program.MapEvent) (original output : policy_map.MapClaimGroup) : Prop where
  state : output.state = original.state
  bounds : output.claims.bounds = original.claims.bounds
  targets : output.claims.targets = original.claims.targets
  premises : ∀ env, ConstraintsHold original.state.val original.claims.premises.val env →
    JointLookupConditions program maps witness source env →
    ConstraintsHold original.state.val output.claims.premises.val env
  origin : MapSupportOrigin program maps witness source original output

private theorem bind_pair_spec {A B C : Type} {command : Result (A × B)}
    {next : A → B → Result C} {before : A × B → Prop} {after : C → Prop}
    (hcommand : command ⦃ before ⦄) (hnext : ∀ a b, before (a, b) → next a b ⦃ after ⦄) :
    (do let (a, b) ← command; next a b) ⦃ after ⦄ :=
  WP.spec_bind hcommand (fun ⟨a, b⟩ hab => hnext a b hab)

theorem append_map_support_spec (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (event : Std.Usize) (hevent : event.val < maps.events.val.length) («omit» : opt.Opt Std.Usize)
    (group : policy_map.MapClaimGroup) (L D : Nat)
    (hmaplen : maps.maps.val.length < Usize.max)
    (hstate : group.state.val.length < Usize.max)
    (haccesses : (maps.events.val[event.val]'hevent).accesses.val.length = maps.maps.val.length)
    (hpredicates : witness.predicates.val.length = maps.maps.val.length)
    (hsource : ∀ (index : Nat) (hi : index < maps.maps.val.length),
      LookupSourceStorage program (maps.maps.val[index]'hi).schema
        (accessesAt (maps.events.val[event.val]'hevent) index) (predicatesAt witness index) D)
    (hcount : ∀ (index : Nat) (_hi : index < maps.maps.val.length),
      lookupCount (accessesAt (maps.events.val[event.val]'hevent) index).val
        (predicatesAt witness index).val ≤ L)
    (hcapacity : group.claims.premises.val.length + maps.maps.val.length * L < Usize.max) :
    policy_map_program.append_map_support program maps witness event «omit» group
      ⦃ result => result.2.claims.premises.val.length ≤ group.claims.premises.val.length + maps.maps.val.length * L ∧
        JointSupportEstablished program maps witness (maps.events.val[event.val]'hevent) group result.2 ⦄ := by
  unfold policy_map_program.append_map_support
  have hev : ¬event >= alloc.vec.Vec.len maps.events := by simpa [alloc.vec.Vec.len] using not_le.mpr hevent
  rw [ite_eq_right hev, alloc.vec.Vec.index_slice_index,
    eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec maps.events event hevent), ok_bind]
  have has : ¬alloc.vec.Vec.len (maps.events.val[event.val]'hevent).accesses != alloc.vec.Vec.len maps.maps := by
    simpa [alloc.vec.Vec.len] using haccesses
  have hps : ¬alloc.vec.Vec.len witness.predicates != alloc.vec.Vec.len maps.maps := by
    simpa [alloc.vec.Vec.len] using hpredicates
  rw [ite_eq_right has, ite_eq_right hps]
  unfold policy_map_program.append_map_support_loop
  apply loop.spec_decr_nat
    (measure := fun s : policy_map.MapClaimGroup × Std.Usize × Bool => maps.maps.val.length - s.2.1.val)
    (inv := fun s : policy_map.MapClaimGroup × Std.Usize × Bool => s.2.1.val ≤ maps.maps.val.length ∧
      s.1.claims.premises.val.length ≤ group.claims.premises.val.length + s.2.1.val * L ∧
      JointSupportEstablished program maps witness (maps.events.val[event.val]'hevent) group s.1)
  · rintro ⟨current, index, valid⟩ ⟨hile, hlength, hbefore⟩
    dsimp only at *
    unfold policy_map_program.append_map_support_loop.body
    by_cases hlt : index < alloc.vec.Vec.len maps.maps
    · rw [ite_eq_left hlt]
      have hi : index.val < maps.maps.val.length := by simpa [alloc.vec.Vec.len] using hlt
      cases valid with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
        exact ⟨le_trans hlength (Nat.add_le_add_left (Nat.mul_le_mul_right L hile) _), hbefore⟩
      | true =>
        simp only [↓reduceIte]
        have hincluded : (match «omit» with
            | .None => ok true
            | .Some value => ok (value != index)) ⦃ fun _ => True ⦄ := by cases «omit» <;> simp
        apply WP.spec_bind hincluded
        intro included _
        have hstep : (if included then do
              let md ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice policy_map_program.MapDeclaration) maps.maps index
              let me ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice policy_map_program.MapEvent) maps.events event
              let av ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec policy_map.MapAccess)) me.accesses index
              let pv ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec Expression)) witness.predicates index
              let lookup ← policy_map.map_lookup_constraints program md.schema av.deref pv.deref
              match lookup with
              | .None => ok (current, false)
              | .Some expressions => do
                let next ← policy_map_program.append_expressions current expressions.deref
                ok (next, true)
            else ok (current, true)) ⦃ result =>
              result.1.claims.premises.val.length ≤ group.claims.premises.val.length + (index.val + 1) * L ∧
              JointSupportEstablished program maps witness (maps.events.val[event.val]'hevent) group result.1 ⦄ := by
          cases included with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
            exact ⟨by nlinarith, hbefore⟩
          | true =>
            simp only [↓reduceIte, alloc.vec.Vec.index_slice_index]
            have ha : index.val < (maps.events.val[event.val]'hevent).accesses.val.length := by omega
            have hp : index.val < witness.predicates.val.length := by omega
            rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec maps.maps index hi), ok_bind,
              eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec maps.events event hevent), ok_bind,
              eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec (maps.events.val[event.val]'hevent).accesses index ha), ok_bind,
              eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec witness.predicates index hp), ok_bind]
            have hr := hsource index.val hi
            have hc := hcount index.val hi
            simp only [accessesAt, predicatesAt, List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hp] at hr hc
            have hlookupcap : lookupCount ((maps.events.val[event.val]'hevent).accesses.val[index.val]'ha).deref.val
                (witness.predicates.val[index.val]'hp).deref.val < Usize.max := by
              have hmul : (index.val + 1) * L ≤ maps.maps.val.length * L := Nat.mul_le_mul_right L (by omega)
              have hL : L ≤ (index.val + 1) * L := by nlinarith
              omega
            apply WP.spec_bind (spec_with_eq _ _ (conjoin_spec _ _ _
              (map_lookup_constraints_spec program (maps.maps.val[index.val]'hi).schema
                ((maps.events.val[event.val]'hevent).accesses.val[index.val]'ha).deref
                (witness.predicates.val[index.val]'hp).deref hr.predicate_representation hr.keys hr.shapes hr.dimension
                hr.template_length hr.access_length hr.predicate_length hlookupcap)
              (map_lookup_cost_spec program (maps.maps.val[index.val]'hi).schema
                ((maps.events.val[event.val]'hevent).accesses.val[index.val]'ha).deref
                (witness.predicates.val[index.val]'hp).deref 0 D hr.predicate_representation hr.keys hr.shapes hr.dimension
                hr.template_length hr.access_length hr.predicate_length hlookupcap hr.alias_cost hr.lookup_cost)))
            intro lookup ⟨hlookupRun, hlookup⟩
            cases lookup with
            | None => simp only [spec_ok]; exact ⟨by nlinarith, hbefore⟩
            | Some expressions =>
              have hexpr : expressions.val.length ≤ L := by simpa only [hlookup.1.1, lookupCount] using hc
              apply WP.spec_bind (spec_with_eq _ _ (append_expressions_spec current expressions.deref
                (by simpa only [hbefore.state] using hstate) (by
                  have hmul := Nat.mul_le_mul_right L (show index.val + 1 ≤ maps.maps.val.length by omega)
                  simp only [Nat.add_mul, Nat.one_mul] at hmul
                  simpa only [alloc.vec.Vec.deref, Slice.from_val] using
                    (show current.claims.premises.val.length + expressions.val.length < Usize.max by omega))
                (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hlookup.1.2.1)
                (by intro expression he
                    have hc := hlookup.2 expression (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using he)
                    have hf := form_limb_cap_le_cost expression 0
                    have := hr.form_capacity
                    omega)))
              intro next ⟨hnextRun, hnext⟩
              rw [spec_ok]
              refine ⟨?_, ⟨hnext.state.trans hbefore.state, hnext.bounds.trans hbefore.bounds,
                hnext.targets.trans hbefore.targets, ?_, ?_⟩⟩
              · simp only [hnext.count, alloc.vec.Vec.deref, Slice.from_val]
                nlinarith
              · intro env hbase hjoint
                have hl := hjoint index.val hi
                simp only [accessesAt, predicatesAt, List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hp] at hl
                have hcurrent := hbefore.premises env hbase hjoint
                have hs := (hnext.premises env).mpr ⟨by simpa only [hbefore.state] using hcurrent,
                  by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hlookup.1.2.2 env hl⟩
                simpa only [hbefore.state] using hs
              · exact MapSupportOrigin.append current next index.val hi expressions hbefore.origin
                  (by simpa only [accessesAt, predicatesAt, List.getD_eq_getElem _ _ ha,
                    List.getD_eq_getElem _ _ hp] using hlookupRun) hnextRun
                  (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hnext)
        apply bind_pair_spec hstep
        intro next nextValid hnext
        apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
        intro index1 hindex1
        have hv : index1.val = index.val + 1 := by simpa using hindex1
        rw [spec_ok]
        dsimp only
        exact ⟨⟨by omega, by simpa only [hv] using hnext.1, hnext.2⟩, by omega⟩
    · rw [ite_eq_right hlt, spec_ok]
      exact ⟨le_trans hlength (Nat.add_le_add_left (Nat.mul_le_mul_right L hile) _), hbefore⟩
  · exact ⟨by simp, by simp, ⟨rfl, rfl, rfl, fun _ h _ => h, MapSupportOrigin.start⟩⟩

structure GlobalEventGroupEstablished (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (source : policy_invariant.InvariantEvent) (native : policy_map_program.MapEvent)
    (hwf : PolicyOperator.TransitionWF source.transition)
    (hm : ∀ cash ∈ source.cash.val, InputsWF (alloc.vec.Vec.deref cash.required).val)
    (group : policy_map.MapClaimGroup) : Prop where
  state : group.state = program.state
  bounds : group.claims.bounds = program.bounds
  premises : ∀ env, SourceSupport program witness.global source env →
    JointLookupConditions program maps witness native env →
    ConstraintsHold program.state.val group.claims.premises.val env
  targets : ∀ env, ConstraintsHold program.state.val group.claims.targets.val env →
    ConstraintsHold program.state.val (invariantList program witness.global) env →
    ConstraintsHold program.state.val (invariantList program witness.global) (PolicyEventClaims.eventNext source hwf env) ∧
    ∀ (j : Nat) (hj : j < source.cash.val.length),
      PolicyEventClaims.CashMaintained source hwf (source.cash.val[j]'hj) (hm _ (List.getElem_mem hj)) env

theorem map_global_event_claims_spec (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (event : Std.Usize) (hevent : event.val < program.events.val.length)
    (hmapEvent : event.val < maps.events.val.length)
    (hwf : PolicyOperator.TransitionWF (program.events.val[event.val]'hevent).transition)
    (hm : ∀ cash ∈ (program.events.val[event.val]'hevent).cash.val,
      InputsWF (alloc.vec.Vec.deref cash.required).val)
    (B C L D : Nat)
    (hr : EventSourceStorage program witness.global (program.events.val[event.val]'hevent)
      (alloc.vec.Vec.deref witness.global.proofs) B C)
    (hmaplen : maps.maps.val.length < Usize.max)
    (haccesses : (maps.events.val[event.val]'hmapEvent).accesses.val.length = maps.maps.val.length)
    (hpredicates : witness.predicates.val.length = maps.maps.val.length)
    (hsource : ∀ (index : Nat) (hi : index < maps.maps.val.length),
      LookupSourceStorage program (maps.maps.val[index]'hi).schema
        (accessesAt (maps.events.val[event.val]'hmapEvent) index) (predicatesAt witness index) D)
    (hcount : ∀ (index : Nat) (_hi : index < maps.maps.val.length),
      lookupCount (accessesAt (maps.events.val[event.val]'hmapEvent) index).val
        (predicatesAt witness index).val ≤ L)
    (hcapacity : eventPremiseCount program witness.global (program.events.val[event.val]'hevent) +
      maps.maps.val.length * L < Usize.max) :
    policy_map_program.map_global_event_claims program maps witness event ⦃ result => match result with
      | .None => True
      | .Some group => GlobalEventGroupEstablished program maps witness (program.events.val[event.val]'hevent)
          (maps.events.val[event.val]'hmapEvent) hwf hm group ⦄ := by
  unfold policy_map_program.map_global_event_claims
  apply WP.spec_bind (conjoin_spec (policy_invariant.event_claims program witness.global event) _ _
    (PolicyProgram.event_claims_spec program witness.global event hevent _ rfl hwf hm B
      (event_source_resources program witness.global _ (alloc.vec.Vec.deref witness.global.proofs) B C hr))
    (event_claims_storage_and_count_spec program witness.global event hevent _ rfl hwf hm
      (alloc.vec.Vec.deref witness.global.proofs) B C hr))
  intro originalResult horiginal
  cases originalResult with
  | None => simp
  | Some original =>
    obtain ⟨invariants, hinvariants, hbounds, hpremises, htargets⟩ := horiginal.1
    have hinvariantList : invariants.val = invariantList program witness.global := hinvariants.2.2.2.2.2.1
    simp only [global_group_eq, ok_bind]
    apply bind_pair_spec (append_map_support_spec program maps witness event hmapEvent .None
      ⟨program.state, original⟩ L D hmaplen hr.state_length haccesses hpredicates hsource hcount
      (by simpa only [horiginal.2.2] using hcapacity))
    intro valid group hgroup
    cases valid with
    | false => simp
    | true =>
      simp only [↓reduceIte, spec_ok]
      refine ⟨hgroup.2.state, hgroup.2.bounds.trans hbounds, ?_, ?_⟩
      · intro env hs hl
        apply hgroup.2.premises env ((hpremises env).mpr ?_) hl
        simpa only [SourceSupport, hinvariantList] using hs
      · intro env ht hi
        have hgt : group.claims.targets = original.targets := hgroup.2.targets
        have hto := htargets env (by simpa only [hgt] using ht)
          (by simpa only [hinvariantList] using hi)
        simpa only [hinvariantList] using hto

end SemArb.Realization.PolicyMapSupport
