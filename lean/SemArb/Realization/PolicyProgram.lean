import SemArb.Realization.PolicyEventClaims
import SemArb.Realization.PolicySourceConstraints

/-! Whole-program implication groups are built from the original initial relation and
native transitions. Acceptance establishes the induction step and every cash prefix. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace SemArb.Realization.PolicyProgram

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.PolicyOperator
open SemArb.Realization.PolicyInvariant SemArb.Realization.PolicyInvariantProgram
open SemArb.Realization.PolicyEvent SemArb.Realization.PolicyTransition
open SemArb.Realization.PolicyEventClaims SemArb.Realization.PolicySourceConstraints
open SemArb.Realization.PolicyState

private theorem bind_pair_spec {A B C : Type} {command : Result (A × B)}
    {next : A → B → Result C} {before : A × B → Prop} {after : C → Prop}
    (hcommand : command ⦃ before ⦄) (hnext : ∀ a b, before (a, b) → next a b ⦃ after ⦄) :
    (do let (a, b) ← command; next a b) ⦃ after ⦄ :=
  WP.spec_bind hcommand (fun ⟨a, b⟩ hab => hnext a b hab)

theorem constraints_hold_append (state : List Std.Usize)
    (left right : List policy_invariant.StateConstraint) (env : Std.Usize → ℚ) :
    ConstraintsHold state (left ++ right) env ↔
      ConstraintsHold state left env ∧ ConstraintsHold state right env := by
  constructor
  · intro h
    exact ⟨constraints_hold_left state left right env h, constraints_hold_right state left right env h⟩
  · rintro ⟨hl, hr⟩ constraint hmem
    rcases List.mem_append.mp hmem with hleft | hright
    · exact hl constraint hleft
    · exact hr constraint hright

def invariantList (program : policy_invariant.InvariantProgram)
    (witness : policy_invariant.InvariantWitness) : List policy_invariant.StateConstraint :=
  witness.invariants.val ++ [wealthFloor program witness.positive_wealth_floor]

def SourceConditions (event : policy_invariant.InvariantEvent) (env : Std.Usize → ℚ) : Prop :=
  ∀ expression ∈ event.transition.constraints.val, 0 ≤ expressionValue expression env

def EventClaimsResult (program : policy_invariant.InvariantProgram)
    (witness : policy_invariant.InvariantWitness) (event : policy_invariant.InvariantEvent)
    (hwf : TransitionWF event.transition)
    (hm : ∀ cash ∈ event.cash.val, InputsWF (alloc.vec.Vec.deref cash.required).val) :
    opt.Opt policy_invariant.InvariantClaimGroup → Prop
  | .None => True
  | .Some group => ∃ invariants : alloc.vec.Vec policy_invariant.StateConstraint,
      ConstraintSetResult program witness (.Some invariants) ∧ group.bounds = program.bounds ∧
      (∀ env, ConstraintsHold program.state.val group.premises.val env ↔
        ConstraintsHold program.state.val program.premises.val env ∧
        ConstraintsHold program.state.val invariants.val env ∧ SourceConditions event env) ∧
      ∀ env, ConstraintsHold program.state.val group.targets.val env →
        ConstraintsHold program.state.val invariants.val env →
        ConstraintsHold program.state.val invariants.val (eventNext event hwf env) ∧
        ∀ (j : Nat) (hj : j < event.cash.val.length),
          CashMaintained event hwf (event.cash.val[j]'hj) (hm _ (List.getElem_mem hj)) env

structure EventSourceResources (program : policy_invariant.InvariantProgram)
    (witness : policy_invariant.InvariantWitness) (event : policy_invariant.InvariantEvent) (B : Nat) : Prop where
  floor : QWF witness.positive_wealth_floor
  wealth : ConstraintResources program.wealth B
  predicates : ∀ constraint ∈ invariantList program witness, ConstraintResources constraint B
  source_conditions : InputsWF event.transition.constraints.val
  dimension : program.dimension.val < Usize.max
  state_length : program.state.val.length < Usize.max
  invariant_length : witness.invariants.val.length + 1 < Usize.max
  initial_length : program.initial.val.length < Usize.max
  updated_length : event.updated.val.length < Usize.max
  cash_length : event.cash.val.length < Usize.max
  posting_length : ∀ path ∈ event.transition.coordinates.val, path.postings.val.length + 1 < Usize.max
  premise_capacity : program.premises.val.length + (witness.invariants.val.length + 1) +
    event.transition.constraints.val.length < Usize.max
  target_capacity : witness.invariants.val.length + 1 + cashCount event event.cash.val.length < Usize.max
  condition_capacity : ∀ source ∈ event.transition.constraints.val,
    2 * (formLimbCap source + 1) + 4 < Usize.max

/-- Actual event-claim construction retains every original joint condition, derives every
changed successor predicate, and includes every native cash-maintenance prefix. -/
theorem event_claims_spec (program : policy_invariant.InvariantProgram)
    (witness : policy_invariant.InvariantWitness) (index : Std.Usize)
    (hi : index.val < program.events.val.length) (event : policy_invariant.InvariantEvent)
    (hevent : program.events.val[index.val]'hi = event) (hwf : TransitionWF event.transition)
    (hm : ∀ cash ∈ event.cash.val, InputsWF (alloc.vec.Vec.deref cash.required).val)
    (B : Nat) (hr : EventSourceResources program witness event B) :
    policy_invariant.event_claims program witness index ⦃ result =>
      EventClaimsResult program witness event hwf hm result ⦄ := by
  unfold policy_invariant.event_claims
  have hinside : ¬index >= alloc.vec.Vec.len program.events := by
    simpa [alloc.vec.Vec.len] using not_le.mpr hi
  rw [ite_eq_right hinside]
  apply WP.spec_bind (invariant_constraints_spec program witness hr.floor hr.state_length
    hr.invariant_length hr.initial_length)
  intro invariants hinvariants
  cases invariants with
  | None => simp [EventClaimsResult]
  | Some invariants =>
    rw [alloc.vec.Vec.index_slice_index,
      eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec program.events index hi), hevent]
    simp only [ok_bind]
    apply WP.spec_bind (state_indices_valid_spec program.dimension (alloc.vec.Vec.deref event.updated)
      (by simpa [alloc.vec.Vec.deref] using hr.updated_length))
    intro updatedValid hupdatedValid
    cases updatedValid with
    | false => simp [EventClaimsResult]
    | true =>
      simp only [↓reduceIte]
      by_cases hbadShape : alloc.vec.Vec.len event.transition.coordinates != alloc.vec.Vec.len event.updated
      · simp [hbadShape, EventClaimsResult]
      · rw [ite_eq_right hbadShape]
        apply WP.spec_bind (transition_constraint_spec program.dimension (alloc.vec.Vec.deref program.state)
          (alloc.vec.Vec.deref event.updated) event.transition hwf program.wealth B hr.wealth hr.dimension
          (by simpa [alloc.vec.Vec.deref] using hr.state_length)
          (by simpa [alloc.vec.Vec.deref] using hr.updated_length)
          (fun path hp => by have := hr.posting_length path hp; omega))
        intro nextWealth hnextWealth
        cases nextWealth with
        | None => simp [EventClaimsResult]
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
          | None => simp [EventClaimsResult]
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
            | false => simp [EventClaimsResult]
            | true =>
              simp only [↓reduceIte]
              rw [vector_clone_eq (opt.Opt.Insts.CoreCloneClone policy_interval.ScalarInterval.Insts.CoreCloneClone)
                program.bounds (fun bound _ => bound_clone_eq bound)]
              simp only [ok_bind, spec_ok, EventClaimsResult]
              have hcash := hallTargets rfl
              have hsuccessors := htargets hcash.1
              refine ⟨invariants, hinvariants, by trivial, ?_, ?_⟩
              · intro env
                have hsource := source_forms_hold_iff program.dimension program.state.val event.transition.constraints.val
                  B conditions (by simpa [alloc.vec.Vec.deref] using hconditions.2) env
                simp only [hallPremises, hpremises, alloc.vec.Vec.deref, Slice.from_val,
                  constraints_hold_append, hsource, SourceConditions, and_assoc]
              · intro env htargetsHold hinvariantsHold
                have hcashHold := hcash.2.2 env htargetsHold
                refine ⟨?_, fun j hj => hcashHold.2 j hj hj⟩
                intro constraint hmem
                obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem
                exact hsuccessors.2 env hcashHold.1 hinvariantsHold j hj hj

end SemArb.Realization.PolicyProgram
