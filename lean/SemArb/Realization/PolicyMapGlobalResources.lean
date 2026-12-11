import SemArb.Realization.PolicyMapFrameResources

/-! Global event claims retain the original event targets and add native lookup
support. All representation capacities follow those original finite source expressions. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000

namespace SemArb.Realization.PolicyMapGlobalResources

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.PolicyOperator
open SemArb.Realization.PolicyInvariant SemArb.Realization.PolicyInvariantProgram
open SemArb.Realization.PolicyProgram SemArb.Realization.PolicyProgramResources
open SemArb.Realization.PolicyProgramVerification SemArb.Realization.PolicyStateCost
open SemArb.Realization.PolicyMapResources SemArb.Realization.PolicyMapEventResources
open SemArb.Realization.PolicyMapEventClaims SemArb.Realization.PolicyMapFrameResources
open SemArb.Realization.PolicyMapSupport SemArb.Realization.PolicyMapProgramClaims

private theorem bind_pair_spec {A B C : Type} {command : Result (A × B)}
    {next : A → B → Result C} {before : A × B → Prop} {after : C → Prop}
    (hcommand : command ⦃ before ⦄) (hnext : ∀ a b, before (a, b) → next a b ⦃ after ⦄) :
    (do let (a, b) ← command; next a b) ⦃ after ⦄ :=
  WP.spec_bind hcommand (fun ⟨a, b⟩ hab => hnext a b hab)

def globalTargetBound (witness : policy_invariant.InvariantWitness)
    (source : policy_invariant.InvariantEvent) : Nat :=
  witness.invariants.val.length + 1 + PolicyEventClaims.cashCount source source.cash.val.length

def jointPremiseBound (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_invariant.InvariantWitness)
    (source : policy_invariant.InvariantEvent) (L : Nat) : Nat :=
  eventPremiseCount program witness source + maps.maps.val.length * L

structure JointSupportBudget (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (native : policy_map_program.MapEvent) (B C D L S T P N F : Nat)
    (proofs : List policy_invariant.ImplicationProof) : Prop where
  map_length : maps.maps.val.length < Usize.max
  access_shape : native.accesses.val.length = maps.maps.val.length
  predicate_shape : witness.predicates.val.length = maps.maps.val.length
  lookups : ∀ (index : Nat) (hi : index < maps.maps.val.length),
    LookupSourceStorage program (maps.maps.val[index]'hi).schema
      (accessesAt native index) (predicatesAt witness index) D
  lookup_count : ∀ (index : Nat) (_hi : index < maps.maps.val.length),
    lookupCount (accessesAt native index).val (predicatesAt witness index).val ≤ L
  normalized_coefficients : D ≤ B
  normalized_remainders : 3 * (B + 1) * D ≤ C
  group : GroupBudget S T (P + maps.maps.val.length * L) N F B C proofs

theorem append_support_source_resources_spec (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (event : Std.Usize) (hevent : event.val < maps.events.val.length) («omit» : opt.Opt Std.Usize)
    (group : policy_map.MapClaimGroup) (proofs : Slice policy_invariant.ImplicationProof)
    (B C D L S T P N F : Nat)
    (source : JointSupportBudget program maps witness (maps.events.val[event.val]'hevent) B C D L S T P N F proofs.val)
    (original : GroupResources group.state.deref group.claims proofs B C)
    (hs : group.state.val.length ≤ S) (ht : group.claims.targets.val.length ≤ T)
    (hp : group.claims.premises.val.length ≤ P) (hn : group.claims.bounds.val.length ≤ N)
    (hf : proofs.val.length ≤ F) :
    policy_map_program.append_map_support program maps witness event «omit» group ⦃ result =>
      GroupResources result.2.state.deref result.2.claims proofs B C ∧
      result.2.claims.premises.val.length ≤ P + maps.maps.val.length * L ∧
      JointSupportEstablished program maps witness (maps.events.val[event.val]'hevent) group result.2 ⦄ :=
  append_map_support_resources_spec program maps witness event hevent «omit» group proofs B C D L S T P N F
    original hs ht hp hn hf source.group source.map_length source.access_shape source.predicate_shape
    source.lookups source.lookup_count source.normalized_coefficients source.normalized_remainders

structure GlobalEventBudget (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (source : policy_invariant.InvariantEvent) (native : policy_map_program.MapEvent)
    (B C D L : Nat) : Prop where
  original : EventSourceStorage program witness.global source witness.global.proofs.deref B C
  transition : TransitionWF source.transition
  maintenance : ∀ cash ∈ source.cash.val, InputsWF cash.required.deref.val
  support : JointSupportBudget program maps witness native B C D L program.state.val.length
    (globalTargetBound witness.global source) (eventPremiseCount program witness.global source)
    program.bounds.val.length witness.global.proofs.val.length witness.global.proofs.val

theorem map_global_event_resources_spec (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (event : Std.Usize) (hevent : event.val < program.events.val.length)
    (hmapEvent : event.val < maps.events.val.length) (B C D L : Nat)
    (hr : GlobalEventBudget program maps witness (program.events.val[event.val]'hevent)
      (maps.events.val[event.val]'hmapEvent) B C D L) :
    policy_map_program.map_global_event_claims program maps witness event ⦃ result => match result with
      | .None => True
      | .Some group => GroupResources group.state.deref group.claims witness.global.proofs.deref B C ∧
          group.claims.premises.val.length ≤ jointPremiseBound program maps witness.global
            (program.events.val[event.val]'hevent) L ∧
          group.state = program.state ∧ group.claims.bounds = program.bounds ⦄ := by
  unfold policy_map_program.map_global_event_claims
  apply WP.spec_bind (conjoin_spec _ _ _
    (event_claims_storage_bounds_spec program witness.global event hevent _ rfl hr.transition hr.maintenance
      witness.global.proofs.deref B C hr.original)
    (event_claims_spec program witness.global event hevent _ rfl hr.transition hr.maintenance B
      (event_source_resources program witness.global _ witness.global.proofs.deref B C hr.original)))
  intro originalResult horiginal
  cases originalResult with
  | None => simp
  | Some original =>
    obtain ⟨invariants, hinvariants, hbounds, hpremises, htargets⟩ := horiginal.2
    simp only [global_group_eq, ok_bind]
    apply bind_pair_spec (append_support_source_resources_spec program maps witness event hmapEvent .None
      ⟨program.state, original⟩ witness.global.proofs.deref B C D L
      program.state.val.length (globalTargetBound witness.global (program.events.val[event.val]'hevent))
      (eventPremiseCount program witness.global (program.events.val[event.val]'hevent))
      program.bounds.val.length witness.global.proofs.val.length
      hr.support horiginal.1.1 (le_refl _) horiginal.1.2.2 (le_of_eq horiginal.1.2.1)
      (by simpa only [hbounds] using le_refl program.bounds.val.length)
      (by simp only [alloc.vec.Vec.deref, Slice.from_val, le_refl]))
    intro valid group hgroup
    cases valid with
    | false => simp
    | true =>
      simp only [↓reduceIte, spec_ok]
      exact ⟨hgroup.1, hgroup.2.1, hgroup.2.2.state, hgroup.2.2.bounds.trans hbounds⟩

end SemArb.Realization.PolicyMapGlobalResources
