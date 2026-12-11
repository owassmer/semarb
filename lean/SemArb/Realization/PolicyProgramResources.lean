import SemArb.Realization.PolicyProgramVerification

/-! The implication checker receives storage bounds derived from the original source and
witness syntax. Neither a constructed claim nor an evaluated expression supplies a premise
about its own correctness or size. These bounds concern representation, not financial state. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace SemArb.Realization.PolicyProgramResources

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.LinearKernel
open SemArb.Realization.PolicyOperator SemArb.Realization.PolicyInvariant
open SemArb.Realization.PolicyInvariantProgram SemArb.Realization.PolicyProgram
open SemArb.Realization.PolicyEvent SemArb.Realization.PolicyTransition
open SemArb.Realization.PolicyEventUpdate
open SemArb.Realization.PolicyEventClaims SemArb.Realization.PolicyCashTargets
open SemArb.Realization.PolicyState SemArb.Realization.PolicyStateCost
open SemArb.Realization.PolicySourceConstraints
open SemArb.Realization.PolicyProgramVerification

private theorem bind_pair_spec {A B C : Type} {command : Result (A × B)}
    {next : A → B → Result C} {before : A × B → Prop} {after : C → Prop}
    (hcommand : command ⦃ before ⦄) (hnext : ∀ a b, before (a, b) → next a b ⦃ after ⦄) :
    (do let (a, b) ← command; next a b) ⦃ after ⦄ :=
  WP.spec_bind hcommand (fun ⟨a, b⟩ hab => hnext a b hab)

def ConstraintStorage (B C : Nat) (constraint : policy_invariant.StateConstraint) : Prop :=
  ConstraintResources constraint B ∧ expressionCost B constraint.remainder ≤ C

def ConstraintsStorage (B C : Nat) (constraints : List policy_invariant.StateConstraint) : Prop :=
  ∀ constraint ∈ constraints, ConstraintStorage B C constraint

theorem constraint_resources_mono (constraint : policy_invariant.StateConstraint) (A B : Nat)
    (h : ConstraintResources constraint A) (hab : A ≤ B) : ConstraintResources constraint B := by
  refine ⟨?_, h.2⟩
  intro q hq
  exact ⟨(h.1 q hq).1, le_trans (h.1 q hq).2 hab⟩

theorem constraints_storage_append (B C : Nat) (left right : List policy_invariant.StateConstraint)
    (hl : ConstraintsStorage B C left) (hr : ConstraintsStorage B C right) :
    ConstraintsStorage B C (left ++ right) := by
  intro constraint hmem
  rcases List.mem_append.mp hmem with hleft | hright
  · exact hl constraint hleft
  · exact hr constraint hright

theorem wealth_floor_storage (program : policy_invariant.InvariantProgram)
    (floor : num.Q) (B C : Nat) (hw : ConstraintResources program.wealth B)
    (hf : QWF floor) (hcost : expressionCost B program.wealth.remainder + qLimbs floor + 3 ≤ C) :
    ConstraintStorage B C (wealthFloor program floor) := by
  refine ⟨⟨hw.1, ?_⟩, ?_⟩
  · exact ⟨hw.2, hf⟩
  · simpa [wealthFloor, expressionCost, Nat.add_assoc] using hcost

/-- Original coefficients, expressions, witness syntax and vector capacities shared by the
initial and event groups. The source wealth functional remains the source's obligation. -/
structure SourceStorage (program : policy_invariant.InvariantProgram)
    (witness : policy_invariant.InvariantWitness)
    (proofs : Slice policy_invariant.ImplicationProof) (B C : Nat) : Prop where
  floor_wf : QWF witness.positive_wealth_floor
  wealth : ConstraintResources program.wealth B
  floor_cost : expressionCost B program.wealth.remainder + qLimbs witness.positive_wealth_floor + 3 ≤ C
  predicates : ConstraintsStorage B C witness.invariants.val
  premises : ConstraintsStorage B C program.premises.val
  bounds : PolicyInterval.BoundsRepresentation (alloc.vec.Vec.deref program.bounds) B
  proof_resources : ∀ proof ∈ proofs.val, ImplicationProofResources B proof
  state_length : program.state.val.length < Usize.max
  invariant_length : witness.invariants.val.length + 1 < Usize.max
  bounds_length : program.bounds.val.length < Usize.max
  proof_length : proofs.val.length < Usize.max
  coefficient_bound : 1 ≤ B
  expression_bound : 2 * B + 6 ≤ C

theorem source_invariants_storage (program : policy_invariant.InvariantProgram)
    (witness : policy_invariant.InvariantWitness) (proofs : Slice policy_invariant.ImplicationProof)
    (B C : Nat) (hr : SourceStorage program witness proofs B C) :
    ConstraintsStorage B C (invariantList program witness) := by
  apply constraints_storage_append B C witness.invariants.val _ hr.predicates
  intro constraint hmem
  have heq : constraint = wealthFloor program witness.positive_wealth_floor := by simpa using hmem
  rw [heq]
  exact wealth_floor_storage program witness.positive_wealth_floor B C hr.wealth hr.floor_wf hr.floor_cost

structure InitialSourceStorage (program : policy_invariant.InvariantProgram)
    (witness : policy_invariant.InvariantWitness)
    (proofs : Slice policy_invariant.ImplicationProof) (B C : Nat) : Prop extends
    SourceStorage program witness proofs B C where
  initial : ConstraintsStorage B C program.initial.val
  premise_length : program.initial.val.length + program.premises.val.length < Usize.max
  coefficient_capacity :
    2 * (B + (program.initial.val.length + program.premises.val.length) * (2 * B + 1) + 2 * B) + 4 < Usize.max
  expression_capacity :
    PolicyNormalization.normalizationStorage (residualCost program.state.val.length (program.initial.val.length + program.premises.val.length) B C) < Usize.max
  proof_capacity : ∀ proof ∈ proofs.val, ImplicationCapacity program.state.val.length
    (program.initial.val.length + program.premises.val.length) B C proof

theorem initial_claims_resources_spec (program : policy_invariant.InvariantProgram)
    (witness : policy_invariant.InvariantWitness) (proofs : Slice policy_invariant.ImplicationProof)
    (B C : Nat) (hr : InitialSourceStorage program witness proofs B C) :
    policy_invariant.initial_claims program witness ⦃ result => match result with
      | .None => True
      | .Some group => GroupResources (alloc.vec.Vec.deref program.state) group proofs B C ⦄ := by
  apply spec_mono (initial_claims_spec program witness hr.floor_wf hr.state_length
    hr.invariant_length hr.premise_length)
  intro result hresult
  cases result with
  | None => trivial
  | Some group =>
    have htargets : group.targets.val = invariantList program witness := hresult.1.2.2.2.2.2.1
    have htargetStorage : ConstraintsStorage B C group.targets.val := by
      rw [htargets]
      exact source_invariants_storage program witness proofs B C hr.toSourceStorage
    have hpremiseStorage : ConstraintsStorage B C group.premises.val := by
      rw [hresult.2.1]
      exact constraints_storage_append B C _ _ hr.initial hr.premises
    have hplen : group.premises.val.length = program.initial.val.length + program.premises.val.length := by
      simp [hresult.2.1]
    refine ⟨fun constraint hmem => (htargetStorage constraint hmem).1,
      fun constraint hmem => (hpremiseStorage constraint hmem).1,
      fun constraint hmem => (htargetStorage constraint hmem).2,
      fun constraint hmem => (hpremiseStorage constraint hmem).2, ?_, hr.proof_resources,
      ?_, ?_, ?_, ?_, hr.proof_length, hr.coefficient_bound, hr.expression_bound, ?_, ?_, ?_⟩
    · simpa only [hresult.2.2] using hr.bounds
    · simpa [alloc.vec.Vec.deref] using hr.state_length
    · simpa [htargets, invariantList] using hr.invariant_length
    · simpa only [hplen] using hr.premise_length
    · simpa only [hresult.2.2] using hr.bounds_length
    · simpa only [hplen] using hr.coefficient_capacity
    · simpa [hplen, alloc.vec.Vec.deref] using hr.expression_capacity
    · simpa [hplen, alloc.vec.Vec.deref] using hr.proof_capacity

def successorSourceCost (B : Nat) (event : policy_invariant.InvariantEvent)
    (constraint : policy_invariant.StateConstraint) : Nat :=
  expressionCost (updateSourceCost B event.transition event.updated.val.length) constraint.remainder +
    weightedSourceCost B B event.transition event.updated.val.length + 1

def ChangedStorageResult (B C : Nat) :
    opt.Opt (alloc.vec.Vec policy_invariant.StateConstraint) → Prop
  | .None => True
  | .Some targets => targets.val.length ≤ 1 ∧ ConstraintsStorage B C targets.val

theorem changed_target_storage_spec (dimension : Std.Usize) (state : Slice Std.Usize)
    (event : policy_invariant.InvariantEvent) (hwf : TransitionWF event.transition)
    (constraint : policy_invariant.StateConstraint) (B C : Nat)
    (hc : ConstraintResources constraint B) (hcost : successorSourceCost B event constraint ≤ C)
    (hdim : dimension.val < Usize.max) (hslen : state.val.length < Usize.max)
    (hulen : event.updated.val.length < Usize.max)
    (hpaths : ∀ path ∈ event.transition.coordinates.val, path.postings.val.length < Usize.max) :
    policy_invariant.changed_target dimension state event constraint ⦃ ChangedStorageResult B C ⦄ := by
  unfold policy_invariant.changed_target
  apply WP.spec_bind (constraint_unchanged_spec state (alloc.vec.Vec.deref event.updated) constraint B hc hslen
    (by simpa [alloc.vec.Vec.deref] using hulen))
  intro unchanged _
  cases unchanged with
  | true => simp [ChangedStorageResult, ConstraintsStorage]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind (transition_constraint_spec dimension state (alloc.vec.Vec.deref event.updated)
      event.transition hwf constraint B hc hdim hslen (by simpa [alloc.vec.Vec.deref] using hulen) hpaths)
    intro result hresult
    cases result with
    | None => simp [ChangedStorageResult]
    | Some target =>
      simp only [policy_invariant.append_constraint]
      apply WP.spec_bind (alloc.vec.Vec.push_spec (alloc.vec.Vec.new policy_invariant.StateConstraint) target
        (by change 0 < Usize.max; omega))
      intro targets htargets
      rw [spec_ok]
      refine ⟨by simp [htargets], ?_⟩
      intro item hitem
      have heq : item = target := by simpa [htargets] using hitem
      subst item
      refine ⟨hresult.2.2.1, le_trans (hresult.2.2.2.2 B) ?_⟩
      simpa [successorSourceCost, alloc.vec.Vec.deref] using hcost

/-- The successor append loop only appends exact source pullbacks; unchanged predicates
contribute no target. Every appended remainder inherits the original transition budget. -/
theorem event_successor_storage_spec (dimension : Std.Usize) (state : alloc.vec.Vec Std.Usize)
    (event : policy_invariant.InvariantEvent) (hwf : TransitionWF event.transition)
    (invariants : alloc.vec.Vec policy_invariant.StateConstraint) (B C : Nat)
    (hc : ∀ constraint ∈ invariants.val, ConstraintResources constraint B)
    (hcost : ∀ constraint ∈ invariants.val, successorSourceCost B event constraint ≤ C)
    (hdim : dimension.val < Usize.max) (hslen : state.val.length < Usize.max)
    (hulen : event.updated.val.length < Usize.max) (hilen : invariants.val.length < Usize.max)
    (hpaths : ∀ path ∈ event.transition.coordinates.val, path.postings.val.length < Usize.max) :
    policy_invariant.event_claims_loop0 dimension state invariants event.updated event.transition.constraints
      event.transition.coordinates event.transition.elapsed event.cash
      (alloc.vec.Vec.new policy_invariant.StateConstraint) 0#usize true ⦃ result => result.2 = true →
        result.1.val.length ≤ invariants.val.length ∧ ConstraintsStorage B C result.1.val ⦄ := by
  unfold policy_invariant.event_claims_loop0
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec policy_invariant.StateConstraint × Std.Usize × Bool =>
      invariants.val.length - s.2.1.val)
    (inv := fun s : alloc.vec.Vec policy_invariant.StateConstraint × Std.Usize × Bool =>
      s.2.1.val ≤ invariants.val.length ∧ (s.2.2 = true →
        s.1.val.length ≤ s.2.1.val ∧ ConstraintsStorage B C s.1.val))
  · rintro ⟨targets, i, valid⟩ ⟨hile, hthrough⟩
    dsimp only at *
    unfold policy_invariant.event_claims_loop0.body
    by_cases hlt : i < alloc.vec.Vec.len invariants
    · rw [ite_eq_left hlt]
      have hi : i.val < invariants.val.length := by simpa [alloc.vec.Vec.len] using hlt
      cases valid with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        rw [alloc.vec.Vec.index_slice_index, eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec invariants i hi)]
        simp only [ok_bind]
        apply WP.spec_bind (changed_target_storage_spec dimension (alloc.vec.Vec.deref state) event hwf
          (invariants.val[i.val]'hi) B C (hc _ (List.getElem_mem hi)) (hcost _ (List.getElem_mem hi))
          hdim (by simpa [alloc.vec.Vec.deref] using hslen) hulen hpaths)
        intro added hadmitted
        cases added with
        | None =>
          simp only [ok_bind]
          apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
          intro i1 hi1
          have hi1v : i1.val = i.val + 1 := by simpa using hi1
          rw [spec_ok]
          dsimp only
          exact ⟨⟨by omega, by simp⟩, by omega⟩
        | Some added =>
          have hbefore := hthrough rfl
          have hcapacity : targets.val.length + added.val.length < Usize.max := by
            have := hbefore.1
            have := hadmitted.1
            omega
          have hstep : (do
              let next ← policy_invariant.append_constraints targets (alloc.vec.Vec.deref added)
              ok (next, true)) ⦃ result => result.2 = true ∧ result.1.val = targets.val ++ added.val ⦄ := by
            apply WP.spec_bind (append_constraints_spec targets (alloc.vec.Vec.deref added)
              (by simpa [alloc.vec.Vec.deref] using hcapacity))
            intro next hnext
            rw [spec_ok]
            exact ⟨rfl, by simpa [alloc.vec.Vec.deref] using hnext⟩
          apply bind_pair_spec hstep
          intro next nextValid hnext
          rcases hnext with ⟨rfl, hnext⟩
          apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
          intro i1 hi1
          have hi1v : i1.val = i.val + 1 := by simpa using hi1
          rw [spec_ok]
          dsimp only
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          intro _
          refine ⟨?_, ?_⟩
          · rw [hnext, List.length_append, hi1v]
            have := hbefore.1
            have := hadmitted.1
            omega
          · rw [hnext]
            exact constraints_storage_append B C _ _ hbefore.2 hadmitted.2
    · rw [ite_eq_right hlt, spec_ok]
      have hend : i.val = invariants.val.length := by
        have : ¬i.val < invariants.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      simpa only [hend] using hthrough
  · simp [ConstraintsStorage]

theorem cash_targets_storage (state : Slice Std.Usize) (event : policy_invariant.InvariantEvent)
    (cash : policy_invariant.CashMaintenance) (hwf : TransitionWF event.transition)
    (hm : InputsWF (alloc.vec.Vec.deref cash.required).val) (targets : alloc.vec.Vec policy_invariant.StateConstraint)
    (B C : Nat) (hB : 1 ≤ B)
    (hcost : ∀ path ∈ event.transition.coordinates.val, cashSourceCost B path cash.required.val ≤ C)
    (hresult : CashTargetsResult state event cash hwf hm (.Some targets)) :
    targets.val.length = cash.required.val.length ∧ ConstraintsStorage B C targets.val := by
  obtain ⟨pathIndex, hp, _, _, _, hlength, htargets⟩ := hresult
  refine ⟨hlength, ?_⟩
  intro target hmem
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem
  have htarget := htargets j hj
  exact ⟨constraint_resources_mono _ 1 B htarget.1 hB,
    le_trans (htarget.2.2 B) (hcost _ (List.getElem_mem hp))⟩

/-- Every cash prefix is appended with its own original path and maintenance expression
budget. No current claim list is assumed to have an adequate representation. -/
theorem event_cash_storage_spec (state : alloc.vec.Vec Std.Usize)
    (event : policy_invariant.InvariantEvent) (hwf : TransitionWF event.transition)
    (hm : ∀ cash ∈ event.cash.val, InputsWF (alloc.vec.Vec.deref cash.required).val)
    (initial : alloc.vec.Vec policy_invariant.StateConstraint) (initialValid : Bool)
    (B C : Nat) (hB : 1 ≤ B)
    (hinitial : initialValid = true → ConstraintsStorage B C initial.val)
    (hcost : ∀ cash ∈ event.cash.val, ∀ path ∈ event.transition.coordinates.val,
      cashSourceCost B path cash.required.val ≤ C)
    (hcapacity : initialValid = true → initial.val.length + cashCount event event.cash.val.length < Usize.max)
    (hslen : state.val.length < Usize.max) (hulen : event.updated.val.length < Usize.max)
    (hclen : event.cash.val.length < Usize.max)
    (hpaths : ∀ path ∈ event.transition.coordinates.val, path.postings.val.length + 1 < Usize.max) :
    policy_invariant.event_claims_loop1 state event.updated event.transition.constraints event.transition.coordinates
      event.transition.elapsed event.cash initial 0#usize initialValid ⦃ result => result.2 = true →
        initialValid = true ∧ result.1.val.length ≤ initial.val.length + cashCount event event.cash.val.length ∧
        ConstraintsStorage B C result.1.val ⦄ := by
  unfold policy_invariant.event_claims_loop1
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec policy_invariant.StateConstraint × Std.Usize × Bool =>
      event.cash.val.length - s.2.1.val)
    (inv := fun s : alloc.vec.Vec policy_invariant.StateConstraint × Std.Usize × Bool =>
      s.2.1.val ≤ event.cash.val.length ∧ (s.2.2 = true → initialValid = true ∧
        s.1.val.length ≤ initial.val.length + cashCount event s.2.1.val ∧ ConstraintsStorage B C s.1.val))
  · rintro ⟨targets, i, valid⟩ ⟨hile, hthrough⟩
    dsimp only at *
    unfold policy_invariant.event_claims_loop1.body
    by_cases hlt : i < alloc.vec.Vec.len event.cash
    · rw [ite_eq_left hlt]
      have hi : i.val < event.cash.val.length := by simpa [alloc.vec.Vec.len] using hlt
      cases valid with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        rw [alloc.vec.Vec.index_slice_index, eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec event.cash i hi)]
        simp only [ok_bind]
        apply WP.spec_bind (cash_targets_spec (alloc.vec.Vec.deref state) event (event.cash.val[i.val]'hi)
          hwf (hm _ (List.getElem_mem hi)) (by simpa [alloc.vec.Vec.deref] using hslen) hulen hpaths)
        intro added hadmitted
        cases added with
        | None =>
          simp only [ok_bind]
          apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
          intro i1 hi1
          have hi1v : i1.val = i.val + 1 := by simpa using hi1
          rw [spec_ok]
          dsimp only
          exact ⟨⟨by omega, by simp⟩, by omega⟩
        | Some added =>
          have hprevious := hthrough rfl
          have hadded := cash_targets_storage (alloc.vec.Vec.deref state) event (event.cash.val[i.val]'hi)
            hwf (hm _ (List.getElem_mem hi)) added B C hB (hcost _ (List.getElem_mem hi)) hadmitted
          have hroom : targets.val.length + added.val.length < Usize.max := by
            have htargetlen := hprevious.2.1
            have htotal := hcapacity hprevious.1
            have hprefix := cashCount_mono event (i.val + 1) event.cash.val.length (by omega)
            rw [cashCount_succ event i.val hi] at hprefix
            have := hadded.1
            omega
          have hstep : (do
              let next ← policy_invariant.append_constraints targets (alloc.vec.Vec.deref added)
              ok (next, true)) ⦃ result => result.2 = true ∧ result.1.val = targets.val ++ added.val ⦄ := by
            apply WP.spec_bind (append_constraints_spec targets (alloc.vec.Vec.deref added)
              (by simpa [alloc.vec.Vec.deref] using hroom))
            intro next hnext
            rw [spec_ok]
            exact ⟨rfl, by simpa [alloc.vec.Vec.deref] using hnext⟩
          apply bind_pair_spec hstep
          intro next nextValid hnext
          rcases hnext with ⟨rfl, hnext⟩
          apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
          intro i1 hi1
          have hi1v : i1.val = i.val + 1 := by simpa using hi1
          rw [spec_ok]
          dsimp only
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          intro _
          refine ⟨hprevious.1, ?_, ?_⟩
          · rw [hnext, List.length_append, hi1v, cashCount_succ event i.val hi, hadded.1]
            have := hprevious.2.1
            omega
          · rw [hnext]
            exact constraints_storage_append B C _ _ hprevious.2.2 hadded.2
    · rw [ite_eq_right hlt, spec_ok]
      have hend : i.val = event.cash.val.length := by
        have : ¬i.val < event.cash.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      simpa only [hend] using hthrough
  · simp [cashCount]
    intro hv
    exact ⟨hv, hinitial hv⟩

theorem source_forms_storage (dimension : Std.Usize) (state : List Std.Usize)
    (sources : List Expression) (forms : alloc.vec.Vec policy_invariant.StateConstraint)
    (B C : Nat) (hform : ∀ source ∈ sources, formLimbCap source ≤ B)
    (hcost : ∀ source ∈ sources, remainderCost B source ≤ C)
    (hforms : SourceForms dimension state sources B sources.length forms) :
    ConstraintsStorage B C forms.val := by
  intro constraint hmem
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem
  have hjs : j < sources.length := by have := hforms.1; omega
  have hf := hforms.2 j hjs
  simp only [SourceForm, sourceAt, formAt, List.getD_eq_getElem _ _ hjs,
    List.getD_eq_getElem _ _ hj] at hf
  exact ⟨constraint_resources_mono _ _ B hf.2.1.2.1 (hform _ (List.getElem_mem hjs)),
    le_trans hf.2.2 (hcost _ (List.getElem_mem hjs))⟩

def eventPremiseCount (program : policy_invariant.InvariantProgram)
    (witness : policy_invariant.InvariantWitness) (event : policy_invariant.InvariantEvent) : Nat :=
  program.premises.val.length + (witness.invariants.val.length + 1) + event.transition.constraints.val.length

structure EventSourceStorage (program : policy_invariant.InvariantProgram)
    (witness : policy_invariant.InvariantWitness) (event : policy_invariant.InvariantEvent)
    (proofs : Slice policy_invariant.ImplicationProof) (B C : Nat) : Prop extends
    SourceStorage program witness proofs B C where
  source_conditions : InputsWF event.transition.constraints.val
  source_form_bound : ∀ source ∈ event.transition.constraints.val, formLimbCap source ≤ B
  source_condition_cost : ∀ source ∈ event.transition.constraints.val, remainderCost B source ≤ C
  successor_cost : ∀ constraint ∈ witness.invariants.val, successorSourceCost B event constraint ≤ C
  floor_successor_cost :
    expressionCost (updateSourceCost B event.transition event.updated.val.length) program.wealth.remainder +
      qLimbs witness.positive_wealth_floor + 3 + weightedSourceCost B B event.transition event.updated.val.length + 1 ≤ C
  cash_cost : ∀ cash ∈ event.cash.val, ∀ path ∈ event.transition.coordinates.val,
    cashSourceCost B path cash.required.val ≤ C
  dimension : program.dimension.val < Usize.max
  initial_length : program.initial.val.length < Usize.max
  updated_length : event.updated.val.length < Usize.max
  cash_length : event.cash.val.length < Usize.max
  posting_length : ∀ path ∈ event.transition.coordinates.val, path.postings.val.length + 1 < Usize.max
  premise_length : eventPremiseCount program witness event < Usize.max
  target_length : witness.invariants.val.length + 1 + cashCount event event.cash.val.length < Usize.max
  coefficient_capacity : 2 * (B + eventPremiseCount program witness event * (2 * B + 1) + 2 * B) + 4 < Usize.max
  expression_capacity : PolicyNormalization.normalizationStorage (residualCost program.state.val.length (eventPremiseCount program witness event) B C) < Usize.max
  proof_capacity : ∀ proof ∈ proofs.val, ImplicationCapacity program.state.val.length
    (eventPremiseCount program witness event) B C proof

theorem invariant_successor_cost (program : policy_invariant.InvariantProgram)
    (witness : policy_invariant.InvariantWitness) (event : policy_invariant.InvariantEvent)
    (proofs : Slice policy_invariant.ImplicationProof) (B C : Nat)
    (hr : EventSourceStorage program witness event proofs B C) :
    ∀ constraint ∈ invariantList program witness, successorSourceCost B event constraint ≤ C := by
  intro constraint hmem
  rcases List.mem_append.mp hmem with hinvariant | hfloor
  · exact hr.successor_cost constraint hinvariant
  · have heq : constraint = wealthFloor program witness.positive_wealth_floor := by simpa using hfloor
    rw [heq]
    simpa [successorSourceCost, wealthFloor, expressionCost, Nat.add_assoc] using hr.floor_successor_cost

/-- The complete executable event constructor inherits its target, premise and interval
representation from original source syntax and the original witness alone. -/
theorem event_claims_storage_bounds_spec (program : policy_invariant.InvariantProgram)
    (witness : policy_invariant.InvariantWitness) (index : Std.Usize)
    (hi : index.val < program.events.val.length) (event : policy_invariant.InvariantEvent)
    (hevent : program.events.val[index.val]'hi = event) (hwf : TransitionWF event.transition)
    (hm : ∀ cash ∈ event.cash.val, InputsWF (alloc.vec.Vec.deref cash.required).val)
    (proofs : Slice policy_invariant.ImplicationProof) (B C : Nat)
    (hr : EventSourceStorage program witness event proofs B C) :
    policy_invariant.event_claims program witness index ⦃ result => match result with
      | .None => True
      | .Some group => GroupResources (alloc.vec.Vec.deref program.state) group proofs B C ∧
          group.premises.val.length = eventPremiseCount program witness event ∧
          group.targets.val.length ≤ witness.invariants.val.length + 1 + cashCount event event.cash.val.length ⦄ := by
  have hconditionCapacity : ∀ source ∈ event.transition.constraints.val,
      2 * (formLimbCap source + 1) + 4 < Usize.max := by
    intro source hsource
    have := hr.source_form_bound source hsource
    have := hr.coefficient_bound
    have := hr.coefficient_capacity
    omega
  unfold policy_invariant.event_claims
  have hinside : ¬index >= alloc.vec.Vec.len program.events := by
    simpa [alloc.vec.Vec.len] using not_le.mpr hi
  rw [ite_eq_right hinside]
  apply WP.spec_bind (invariant_constraints_spec program witness hr.floor_wf hr.state_length
    hr.invariant_length hr.initial_length)
  intro invariants hinvariants
  cases invariants with
  | None => simp
  | Some invariants =>
    rw [alloc.vec.Vec.index_slice_index,
      eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec program.events index hi), hevent]
    simp only [ok_bind]
    apply WP.spec_bind (state_indices_valid_spec program.dimension (alloc.vec.Vec.deref event.updated)
      (by simpa [alloc.vec.Vec.deref] using hr.updated_length))
    intro updatedValid _
    cases updatedValid with
    | false => simp
    | true =>
      simp only [↓reduceIte]
      by_cases hbadShape : alloc.vec.Vec.len event.transition.coordinates != alloc.vec.Vec.len event.updated
      · simp [hbadShape]
      · rw [ite_eq_right hbadShape]
        apply WP.spec_bind (transition_constraint_spec program.dimension (alloc.vec.Vec.deref program.state)
          (alloc.vec.Vec.deref event.updated) event.transition hwf program.wealth B hr.wealth hr.dimension
          (by simpa [alloc.vec.Vec.deref] using hr.state_length)
          (by simpa [alloc.vec.Vec.deref] using hr.updated_length)
          (fun path hp => by have := hr.posting_length path hp; omega))
        intro nextWealth _
        cases nextWealth with
        | None => simp
        | Some nextWealth =>
          have hilist : invariants.val = invariantList program witness := hinvariants.2.2.2.2.2.1
          have hilen : invariants.val.length = witness.invariants.val.length + 1 := by
            simp [hilist, invariantList]
          have histore : ConstraintsStorage B C invariants.val := by
            rw [hilist]
            exact source_invariants_storage program witness proofs B C hr.toSourceStorage
          have hinext : ∀ constraint ∈ invariants.val, successorSourceCost B event constraint ≤ C := by
            rw [hilist]
            exact invariant_successor_cost program witness event proofs B C hr
          rw [vector_clone_eq policy_invariant.StateConstraint.Insts.CoreCloneClone program.premises
            (fun constraint _ => constraint_clone_eq constraint)]
          simp only [ok_bind]
          apply WP.spec_bind (append_constraints_spec program.premises (alloc.vec.Vec.deref invariants)
            (by simp only [alloc.vec.Vec.deref, Slice.from_val]; rw [hilen];
                have := hr.premise_length; unfold eventPremiseCount at this; omega))
          intro premises hpremises
          apply WP.spec_bind (transition_constraints_spec program.dimension (alloc.vec.Vec.deref program.state)
            event.transition B hr.source_conditions (by simpa [alloc.vec.Vec.deref] using hr.state_length)
            (by have := hr.premise_length; unfold eventPremiseCount at this; omega) hconditionCapacity)
          intro conditions hconditions
          cases conditions with
          | None => simp
          | Some conditions =>
            have hclen : conditions.val.length = event.transition.constraints.val.length := hconditions.2.1
            have hplen : premises.val.length = program.premises.val.length + invariants.val.length := by
              simp [hpremises, alloc.vec.Vec.deref]
            have hcstore : ConstraintsStorage B C conditions.val :=
              source_forms_storage program.dimension program.state.val event.transition.constraints.val conditions
                B C hr.source_form_bound hr.source_condition_cost
                (by simpa [alloc.vec.Vec.deref] using hconditions.2)
            apply WP.spec_bind (append_constraints_spec premises (alloc.vec.Vec.deref conditions)
              (by simp only [alloc.vec.Vec.deref, Slice.from_val]; rw [hplen, hilen, hclen];
                  exact hr.premise_length))
            intro allPremises hallPremises
            have hfullplen : allPremises.val.length = eventPremiseCount program witness event := by
              simp only [hallPremises, alloc.vec.Vec.deref, Slice.from_val, List.length_append]
              rw [hplen, hilen, hclen]
              rfl
            have hpstore : ConstraintsStorage B C allPremises.val := by
              simp only [hallPremises, hpremises, alloc.vec.Vec.deref, Slice.from_val]
              exact constraints_storage_append B C _ _
                (constraints_storage_append B C _ _ hr.premises histore) hcstore
            apply bind_pair_spec (event_successor_storage_spec program.dimension program.state event hwf
              invariants B C (fun constraint hmem => (histore constraint hmem).1) hinext hr.dimension
              hr.state_length hr.updated_length (by rw [hilen]; exact hr.invariant_length)
              (fun path hp => by have := hr.posting_length path hp; omega))
            intro targets valid htargets
            dsimp only at htargets
            apply bind_pair_spec (event_cash_storage_spec program.state event hwf hm targets valid B C
              hr.coefficient_bound (fun hv => (htargets hv).2) hr.cash_cost
              (by
                intro hv
                have hlength := (htargets hv).1
                rw [hilen] at hlength
                have hcapacity := hr.target_length
                omega)
              hr.state_length hr.updated_length hr.cash_length hr.posting_length)
            intro allTargets allValid hallTargets
            dsimp only at hallTargets
            cases allValid with
            | false => simp
            | true =>
              simp only [↓reduceIte]
              rw [vector_clone_eq (opt.Opt.Insts.CoreCloneClone policy_interval.ScalarInterval.Insts.CoreCloneClone)
                program.bounds (fun bound _ => bound_clone_eq bound)]
              simp only [ok_bind, spec_ok]
              have htstore := (hallTargets rfl).2.2
              have htlen : allTargets.val.length < Usize.max := by
                have ht := (hallTargets rfl).2.1
                have hs := (htargets (hallTargets rfl).1).1
                rw [hilen] at hs
                have := hr.target_length
                omega
              have htargetbound : allTargets.val.length ≤ witness.invariants.val.length + 1 +
                  cashCount event event.cash.val.length := by
                have ht := (hallTargets rfl).2.1
                have hs := (htargets (hallTargets rfl).1).1
                rw [hilen] at hs
                omega
              refine ⟨?_, hfullplen, htargetbound⟩
              refine ⟨fun constraint hmem => (htstore constraint hmem).1,
                fun constraint hmem => (hpstore constraint hmem).1,
                fun constraint hmem => (htstore constraint hmem).2,
                fun constraint hmem => (hpstore constraint hmem).2,
                hr.bounds, hr.proof_resources, ?_, htlen, ?_, hr.bounds_length,
                hr.proof_length, hr.coefficient_bound, hr.expression_bound, ?_, ?_, ?_⟩
              · simpa [alloc.vec.Vec.deref] using hr.state_length
              · simpa only [hfullplen] using hr.premise_length
              · simpa only [hfullplen] using hr.coefficient_capacity
              · simpa [hfullplen, alloc.vec.Vec.deref] using hr.expression_capacity
              · simpa [hfullplen, alloc.vec.Vec.deref] using hr.proof_capacity

theorem event_claims_storage_and_count_spec (program : policy_invariant.InvariantProgram)
    (witness : policy_invariant.InvariantWitness) (index : Std.Usize)
    (hi : index.val < program.events.val.length) (event : policy_invariant.InvariantEvent)
    (hevent : program.events.val[index.val]'hi = event) (hwf : TransitionWF event.transition)
    (hm : ∀ cash ∈ event.cash.val, InputsWF (alloc.vec.Vec.deref cash.required).val)
    (proofs : Slice policy_invariant.ImplicationProof) (B C : Nat)
    (hr : EventSourceStorage program witness event proofs B C) :
    policy_invariant.event_claims program witness index ⦃ result => match result with
      | .None => True
      | .Some group => GroupResources (alloc.vec.Vec.deref program.state) group proofs B C ∧
          group.premises.val.length = eventPremiseCount program witness event ⦄ := by
  apply spec_mono (event_claims_storage_bounds_spec program witness index hi event hevent hwf hm proofs B C hr)
  intro result hresult
  cases result with
  | None => trivial
  | Some group => exact ⟨hresult.1, hresult.2.1⟩

theorem event_claims_resources_spec (program : policy_invariant.InvariantProgram)
    (witness : policy_invariant.InvariantWitness) (index : Std.Usize)
    (hi : index.val < program.events.val.length) (event : policy_invariant.InvariantEvent)
    (hevent : program.events.val[index.val]'hi = event) (hwf : TransitionWF event.transition)
    (hm : ∀ cash ∈ event.cash.val, InputsWF (alloc.vec.Vec.deref cash.required).val)
    (proofs : Slice policy_invariant.ImplicationProof) (B C : Nat)
    (hr : EventSourceStorage program witness event proofs B C) :
    policy_invariant.event_claims program witness index ⦃ result => match result with
      | .None => True
      | .Some group => GroupResources (alloc.vec.Vec.deref program.state) group proofs B C ⦄ := by
  refine spec_mono (event_claims_storage_and_count_spec program witness index hi event hevent
    hwf hm proofs B C hr) ?_
  intro result hresult
  cases result with
  | None => trivial
  | Some group => exact hresult.1

theorem event_source_resources (program : policy_invariant.InvariantProgram)
    (witness : policy_invariant.InvariantWitness) (event : policy_invariant.InvariantEvent)
    (proofs : Slice policy_invariant.ImplicationProof) (B C : Nat)
    (hr : EventSourceStorage program witness event proofs B C) :
    EventSourceResources program witness event B := by
  refine ⟨hr.floor_wf, hr.wealth, ?_, hr.source_conditions, hr.dimension, hr.state_length,
    hr.invariant_length, hr.initial_length, hr.updated_length, hr.cash_length, hr.posting_length,
    hr.premise_length, hr.target_length, ?_⟩
  · intro constraint hmem
    exact (source_invariants_storage program witness proofs B C hr.toSourceStorage constraint hmem).1
  · intro source hsource
    have := hr.source_form_bound source hsource
    have := hr.coefficient_bound
    have := hr.coefficient_capacity
    omega

/-- The existential sizes are selected from bounds on the original source and witness.
They may differ between event groups; no generated claim appears in this structure. -/
structure OriginalProgramStorage (program : policy_invariant.InvariantProgram)
    (witness : policy_invariant.InvariantWitness) (B : Nat) : Prop where
  initial : ∃ C, InitialSourceStorage program witness (alloc.vec.Vec.deref witness.proofs) B C
  events : ∀ event ∈ program.events.val,
    ∃ C, EventSourceStorage program witness event (alloc.vec.Vec.deref witness.proofs) B C
  event_length : program.events.val.length < Usize.max
  event_wf : ∀ event ∈ program.events.val, TransitionWF event.transition
  maintenance_wf : ∀ event ∈ program.events.val, ∀ cash ∈ event.cash.val,
    InputsWF (alloc.vec.Vec.deref cash.required).val

theorem original_program_resources (program : policy_invariant.InvariantProgram)
    (witness : policy_invariant.InvariantWitness) (B : Nat)
    (source : OriginalProgramStorage program witness B) : ProgramSourceResources program witness B := by
  obtain ⟨C, initial⟩ := source.initial
  refine ⟨initial.floor_wf, initial.state_length, initial.invariant_length, initial.premise_length,
    source.event_length, source.event_wf, source.maintenance_wf, ?_⟩
  intro event hevent
  obtain ⟨D, resources⟩ := source.events event hevent
  exact event_source_resources program witness event (alloc.vec.Vec.deref witness.proofs) B D resources

theorem original_claim_construction_storage (program : policy_invariant.InvariantProgram)
    (witness : policy_invariant.InvariantWitness) (B : Nat)
    (source : OriginalProgramStorage program witness B) : ClaimConstructionStorage program witness := by
  refine ⟨?_, ?_⟩
  · obtain ⟨C, initial⟩ := source.initial
    apply spec_mono (initial_claims_resources_spec program witness (alloc.vec.Vec.deref witness.proofs) B C initial)
    intro result hresult
    cases result with
    | None => trivial
    | Some group => exact ⟨B, C, hresult⟩
  · intro index hi
    let event := program.events.val[index.val]'hi
    have hmember : event ∈ program.events.val := List.getElem_mem hi
    obtain ⟨C, resources⟩ := source.events event hmember
    apply spec_mono (event_claims_resources_spec program witness index hi event rfl
      (source.event_wf event hmember) (source.maintenance_wf event hmember)
      (alloc.vec.Vec.deref witness.proofs) B C resources)
    intro result hresult
    cases result with
    | None => trivial
    | Some group => exact ⟨B, C, hresult⟩

/-- Whole-kernel soundness has only original source/witness representation premises.
The actual initial and event constructors earn all claim storage properties, and the actual
streaming checker consumes exactly every source-owned obligation and every proof entry. -/
theorem check_invariant_program_source_spec (program : policy_invariant.InvariantProgram)
    (witness : policy_invariant.InvariantWitness) (B : Nat)
    (source : OriginalProgramStorage program witness B) :
    policy_invariant.check_invariant_program program witness ⦃ result => match result with
      | .Established _ => ProgramEstablished program witness B (original_program_resources program witness B source)
      | .Rejected _ | .Refuted _ _ _ => True ⦄ :=
  check_invariant_program_spec program witness B (original_program_resources program witness B source)
    (original_claim_construction_storage program witness B source)

end SemArb.Realization.PolicyProgramResources
