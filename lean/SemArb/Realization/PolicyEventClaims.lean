import SemArb.Realization.PolicyInvariantProgram
import SemArb.Realization.PolicyTransition
import SemArb.Realization.PolicyCashTargets

/-! Every changed successor predicate and every native cash prefix enters the original
event's implication group. Only a proved structural frame can omit a successor target. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace SemArb.Realization.PolicyEventClaims

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.PolicyOperator
open SemArb.Realization.PolicyInvariant SemArb.Realization.PolicyInvariantProgram
open SemArb.Realization.PolicyEvent SemArb.Realization.PolicyTransition
open SemArb.Realization.PolicyCashTargets
open scoped BigOperators

private theorem bind_pair_spec {A B C : Type} {command : Result (A × B)}
    {next : A → B → Result C} {before : A × B → Prop} {after : C → Prop}
    (hcommand : command ⦃ before ⦄) (hnext : ∀ a b, before (a, b) → next a b ⦃ after ⦄) :
    (do let (a, b) ← command; next a b) ⦃ after ⦄ :=
  WP.spec_bind hcommand (fun ⟨a, b⟩ hab => hnext a b hab)

def eventNext (event : policy_invariant.InvariantEvent) (hwf : TransitionWF event.transition)
    (env : Std.Usize → ℚ) : Std.Usize → ℚ :=
  nativeNext event.updated.val event.transition hwf event.updated.val.length env

theorem constraints_hold_left (state : List Std.Usize) (left right : List policy_invariant.StateConstraint)
    (env : Std.Usize → ℚ) (h : ConstraintsHold state (left ++ right) env) : ConstraintsHold state left env := by
  intro constraint hmem
  exact h constraint (List.mem_append_left _ hmem)

theorem constraints_hold_right (state : List Std.Usize) (left right : List policy_invariant.StateConstraint)
    (env : Std.Usize → ℚ) (h : ConstraintsHold state (left ++ right) env) : ConstraintsHold state right env := by
  intro constraint hmem
  exact h constraint (List.mem_append_right _ hmem)

def ChangedTargetsResult (state : Slice Std.Usize) (event : policy_invariant.InvariantEvent)
    (hwf : TransitionWF event.transition) (constraint : policy_invariant.StateConstraint) :
    opt.Opt (alloc.vec.Vec policy_invariant.StateConstraint) → Prop
  | .None => True
  | .Some targets => targets.val.length ≤ 1 ∧
      ∀ env, ConstraintsHold state.val targets.val env → 0 ≤ constraintValue state.val constraint env →
        0 ≤ constraintValue state.val constraint (eventNext event hwf env)

theorem changed_target_spec (dimension : Std.Usize) (state : Slice Std.Usize)
    (event : policy_invariant.InvariantEvent) (hwf : TransitionWF event.transition)
    (constraint : policy_invariant.StateConstraint) (B : Nat) (hc : ConstraintResources constraint B)
    (hdim : dimension.val < Usize.max) (hslen : state.val.length < Usize.max)
    (hulen : event.updated.val.length < Usize.max)
    (hpaths : ∀ path ∈ event.transition.coordinates.val, path.postings.val.length < Usize.max) :
    policy_invariant.changed_target dimension state event constraint ⦃ result =>
      ChangedTargetsResult state event hwf constraint result ⦄ := by
  unfold policy_invariant.changed_target
  apply WP.spec_bind (constraint_unchanged_spec state (alloc.vec.Vec.deref event.updated) constraint B hc hslen
    (by simpa [alloc.vec.Vec.deref] using hulen))
  intro unchanged hunchanged
  cases unchanged with
  | true =>
    simp only [↓reduceIte, spec_ok, ChangedTargetsResult]
    refine ⟨by simp, ?_⟩
    intro env _ hcurrent
    rw [constraint_frame state (alloc.vec.Vec.deref event.updated) constraint B hc (hunchanged rfl)
      env (eventNext event hwf env) (fun coordinate hnot =>
        nativeNext_frame event.updated.val event.transition hwf event.updated.val.length (le_refl _) coordinate
          (by simpa [alloc.vec.Vec.deref] using hnot) env)]
    exact hcurrent
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind (transition_constraint_spec dimension state (alloc.vec.Vec.deref event.updated)
      event.transition hwf constraint B hc hdim hslen (by simpa [alloc.vec.Vec.deref] using hulen) hpaths)
    intro result hresult
    cases result with
    | None => simp [ChangedTargetsResult]
    | Some target =>
      simp only [policy_invariant.append_constraint]
      apply WP.spec_bind (alloc.vec.Vec.push_spec (alloc.vec.Vec.new policy_invariant.StateConstraint) target
        (by change 0 < Usize.max; omega))
      intro targets htargets
      rw [spec_ok]
      refine ⟨by simp [htargets], ?_⟩
      intro env htargetsHold _
      have htarget := htargetsHold target (by simp [htargets])
      have hvalue := hresult.2.2.2.1 env
      simpa [alloc.vec.Vec.deref, eventNext, hvalue] using htarget

def SuccessorsThrough (state : List Std.Usize) (event : policy_invariant.InvariantEvent)
    (hwf : TransitionWF event.transition) (invariants : alloc.vec.Vec policy_invariant.StateConstraint)
    (count : Nat) (targets : alloc.vec.Vec policy_invariant.StateConstraint) : Prop :=
  targets.val.length ≤ count ∧ ∀ env, ConstraintsHold state targets.val env →
    ConstraintsHold state invariants.val env →
      ∀ (j : Nat) (hj : j < invariants.val.length), j < count →
        0 ≤ constraintValue state (invariants.val[j]'hj) (eventNext event hwf env)

theorem successors_extend (state : List Std.Usize) (event : policy_invariant.InvariantEvent)
    (hwf : TransitionWF event.transition) (invariants : alloc.vec.Vec policy_invariant.StateConstraint)
    (count : Nat) (hc : count < invariants.val.length)
    (before added after : alloc.vec.Vec policy_invariant.StateConstraint)
    (hbefore : SuccessorsThrough state event hwf invariants count before)
    (hadded : added.val.length ≤ 1 ∧ ∀ env, ConstraintsHold state added.val env →
      0 ≤ constraintValue state (invariants.val[count]'hc) env →
      0 ≤ constraintValue state (invariants.val[count]'hc) (eventNext event hwf env))
    (hafter : after.val = before.val ++ added.val) :
    SuccessorsThrough state event hwf invariants (count + 1) after := by
  refine ⟨by simp only [hafter, List.length_append]; have := hbefore.1; have := hadded.1; omega, ?_⟩
  intro env htargets hinvariants j hj hjn
  have hall : ConstraintsHold state (before.val ++ added.val) env := by simpa only [hafter] using htargets
  by_cases heq : j = count
  · subst j
    exact hadded.2 env (constraints_hold_right _ _ _ _ hall) (hinvariants _ (List.getElem_mem hc))
  · exact hbefore.2 env (constraints_hold_left _ _ _ _ hall) hinvariants j hj (by omega)

theorem event_successor_targets_spec (dimension : Std.Usize) (state : alloc.vec.Vec Std.Usize)
    (event : policy_invariant.InvariantEvent) (hwf : TransitionWF event.transition)
    (invariants : alloc.vec.Vec policy_invariant.StateConstraint) (B : Nat)
    (hc : ∀ constraint ∈ invariants.val, ConstraintResources constraint B)
    (hdim : dimension.val < Usize.max) (hslen : state.val.length < Usize.max)
    (hulen : event.updated.val.length < Usize.max) (hilen : invariants.val.length < Usize.max)
    (hpaths : ∀ path ∈ event.transition.coordinates.val, path.postings.val.length < Usize.max) :
    policy_invariant.event_claims_loop0 dimension state invariants event.updated event.transition.constraints
      event.transition.coordinates event.transition.elapsed event.cash
      (alloc.vec.Vec.new policy_invariant.StateConstraint) 0#usize true ⦃ result => result.2 = true →
        SuccessorsThrough state.val event hwf invariants invariants.val.length result.1 ⦄ := by
  unfold policy_invariant.event_claims_loop0
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec policy_invariant.StateConstraint × Std.Usize × Bool =>
      invariants.val.length - s.2.1.val)
    (inv := fun s : alloc.vec.Vec policy_invariant.StateConstraint × Std.Usize × Bool =>
      s.2.1.val ≤ invariants.val.length ∧ (s.2.2 = true → SuccessorsThrough state.val event hwf invariants s.2.1.val s.1))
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
        apply WP.spec_bind (changed_target_spec dimension (alloc.vec.Vec.deref state) event hwf
          (invariants.val[i.val]'hi) B (hc _ (List.getElem_mem hi)) hdim
          (by simpa [alloc.vec.Vec.deref] using hslen) hulen hpaths)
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
          simpa only [hi1v] using successors_extend state.val event hwf invariants i.val hi targets added next
            hbefore (by simpa [ChangedTargetsResult, alloc.vec.Vec.deref] using hadmitted)
            (by simpa [alloc.vec.Vec.deref] using hnext)
    · rw [ite_eq_right hlt, spec_ok]
      have hend : i.val = invariants.val.length := by
        have : ¬i.val < invariants.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      simpa only [hend] using hthrough
  · simp [SuccessorsThrough]

def CashMaintained (event : policy_invariant.InvariantEvent) (hwf : TransitionWF event.transition)
    (cash : policy_invariant.CashMaintenance) (hm : InputsWF (alloc.vec.Vec.deref cash.required).val)
    (env : Std.Usize → ℚ) : Prop :=
  ∃ (pathIndex : Std.Usize) (hp : pathIndex.val < event.transition.coordinates.val.length),
    event.updated.val.getD pathIndex.val 0#usize = cash.coordinate ∧
    (event.transition.coordinates.val[pathIndex.val]'hp).opening = .Input cash.coordinate ∧
    cash.required.val.length = (event.transition.coordinates.val[pathIndex.val]'hp).postings.val.length + 1 ∧
    ∀ j, j < cash.required.val.length → 0 ≤ surplusValue (event.transition.coordinates.val[pathIndex.val]'hp)
      (hwf _ (List.getElem_mem hp)) (alloc.vec.Vec.deref cash.required) hm j env

theorem cash_targets_establish (state : Slice Std.Usize) (event : policy_invariant.InvariantEvent)
    (hwf : TransitionWF event.transition) (cash : policy_invariant.CashMaintenance)
    (hm : InputsWF (alloc.vec.Vec.deref cash.required).val) (targets : alloc.vec.Vec policy_invariant.StateConstraint)
    (hresult : CashTargetsResult state event cash hwf hm (.Some targets)) :
    targets.val.length = cash.required.val.length ∧ ∀ env, ConstraintsHold state.val targets.val env →
      CashMaintained event hwf cash hm env := by
  obtain ⟨pathIndex, hp, hcoordinate, hopening, hrequired, hlength, htargets⟩ := hresult
  refine ⟨hlength, ?_⟩
  intro env hholds
  refine ⟨pathIndex, hp, hcoordinate, hopening, hrequired, ?_⟩
  intro j hj
  have hjt : j < targets.val.length := by omega
  have hnonnegative := hholds _ (List.getElem_mem hjt)
  rw [(htargets j hjt).2.1 env] at hnonnegative
  exact hnonnegative

def cashCountAt (event : policy_invariant.InvariantEvent) (j : Nat) : Nat :=
  if hj : j < event.cash.val.length then (event.cash.val[j]'hj).required.val.length else 0

def cashCount (event : policy_invariant.InvariantEvent) (count : Nat) : Nat :=
  ∑ j ∈ Finset.range count, cashCountAt event j

theorem cashCount_succ (event : policy_invariant.InvariantEvent) (count : Nat)
    (hc : count < event.cash.val.length) :
    cashCount event (count + 1) = cashCount event count + (event.cash.val[count]'hc).required.val.length := by
  simp [cashCount, Finset.sum_range_succ, cashCountAt, hc]

theorem cashCount_mono (event : policy_invariant.InvariantEvent) (m n : Nat) (hle : m ≤ n) :
    cashCount event m ≤ cashCount event n := by
  unfold cashCount
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle)
  intro _ _ _
  exact Nat.zero_le _

def CashTargetsThrough (state : List Std.Usize) (event : policy_invariant.InvariantEvent)
    (hwf : TransitionWF event.transition)
    (hm : ∀ cash ∈ event.cash.val, InputsWF (alloc.vec.Vec.deref cash.required).val)
    (initial : alloc.vec.Vec policy_invariant.StateConstraint) (count : Nat)
    (targets : alloc.vec.Vec policy_invariant.StateConstraint) : Prop :=
  targets.val.length ≤ initial.val.length + cashCount event count ∧
  ∀ env, ConstraintsHold state targets.val env → ConstraintsHold state initial.val env ∧
    ∀ (j : Nat) (hj : j < event.cash.val.length), j < count →
      CashMaintained event hwf (event.cash.val[j]'hj) (hm _ (List.getElem_mem hj)) env

theorem cash_targets_extend (state : List Std.Usize) (event : policy_invariant.InvariantEvent)
    (hwf : TransitionWF event.transition)
    (hm : ∀ cash ∈ event.cash.val, InputsWF (alloc.vec.Vec.deref cash.required).val)
    (initial : alloc.vec.Vec policy_invariant.StateConstraint) (count : Nat) (hc : count < event.cash.val.length)
    (before added after : alloc.vec.Vec policy_invariant.StateConstraint)
    (hbefore : CashTargetsThrough state event hwf hm initial count before)
    (hadded : added.val.length = (event.cash.val[count]'hc).required.val.length ∧
      ∀ env, ConstraintsHold state added.val env → CashMaintained event hwf (event.cash.val[count]'hc)
        (hm _ (List.getElem_mem hc)) env)
    (hafter : after.val = before.val ++ added.val) :
    CashTargetsThrough state event hwf hm initial (count + 1) after := by
  refine ⟨?_, ?_⟩
  · rw [hafter, List.length_append, cashCount_succ event count hc, hadded.1]
    have := hbefore.1
    omega
  · intro env hholds
    have hall : ConstraintsHold state (before.val ++ added.val) env := by simpa only [hafter] using hholds
    have hprevious := hbefore.2 env (constraints_hold_left _ _ _ _ hall)
    refine ⟨hprevious.1, ?_⟩
    intro j hj hjn
    by_cases heq : j = count
    · subst j
      exact hadded.2 env (constraints_hold_right _ _ _ _ hall)
    · exact hprevious.2 j hj (by omega)

/-- Every cash-maintenance row contributes its complete original prefix list; a failed
prior successor group cannot be revived by the cash fold. -/
theorem event_cash_targets_spec (state : alloc.vec.Vec Std.Usize)
    (event : policy_invariant.InvariantEvent) (hwf : TransitionWF event.transition)
    (hm : ∀ cash ∈ event.cash.val, InputsWF (alloc.vec.Vec.deref cash.required).val)
    (initial : alloc.vec.Vec policy_invariant.StateConstraint) (initialValid : Bool)
    (hcapacity : initialValid = true → initial.val.length + cashCount event event.cash.val.length < Usize.max)
    (hslen : state.val.length < Usize.max) (hulen : event.updated.val.length < Usize.max)
    (hclen : event.cash.val.length < Usize.max)
    (hpaths : ∀ path ∈ event.transition.coordinates.val, path.postings.val.length + 1 < Usize.max) :
    policy_invariant.event_claims_loop1 state event.updated event.transition.constraints event.transition.coordinates
      event.transition.elapsed event.cash initial 0#usize initialValid ⦃ result => result.2 = true →
        initialValid = true ∧ CashTargetsThrough state.val event hwf hm initial event.cash.val.length result.1 ⦄ := by
  unfold policy_invariant.event_claims_loop1
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec policy_invariant.StateConstraint × Std.Usize × Bool =>
      event.cash.val.length - s.2.1.val)
    (inv := fun s : alloc.vec.Vec policy_invariant.StateConstraint × Std.Usize × Bool =>
      s.2.1.val ≤ event.cash.val.length ∧ (s.2.2 = true → initialValid = true ∧
        CashTargetsThrough state.val event hwf hm initial s.2.1.val s.1))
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
          have hadded := cash_targets_establish (alloc.vec.Vec.deref state) event hwf (event.cash.val[i.val]'hi)
            (hm _ (List.getElem_mem hi)) added hadmitted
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
          refine ⟨hprevious.1, ?_⟩
          simpa only [hi1v] using cash_targets_extend state.val event hwf hm initial i.val hi targets added next
            hprevious.2 (by simpa [alloc.vec.Vec.deref] using hadded) (by simpa [alloc.vec.Vec.deref] using hnext)
    · rw [ite_eq_right hlt, spec_ok]
      have hend : i.val = event.cash.val.length := by
        have : ¬i.val < event.cash.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      simpa only [hend] using hthrough
  · simp [CashTargetsThrough, cashCount]

end SemArb.Realization.PolicyEventClaims
