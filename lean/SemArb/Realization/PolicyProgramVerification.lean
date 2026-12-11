import SemArb.Realization.PolicyProgram

/-! The extracted streaming checker establishes the original initial relation and every
native induction step. Its cursor consumes precisely the claims constructed by the kernel. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace SemArb.Realization.PolicyProgramVerification

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.PolicyOperator
open SemArb.Realization.PolicyInvariant SemArb.Realization.PolicyInvariantProgram
open SemArb.Realization.PolicyEventClaims SemArb.Realization.PolicyProgram

private theorem bind_triple_spec {A B C D : Type} {command : Result (A × B × C)}
    {next : A → B → C → Result D} {before : A × B × C → Prop} {after : D → Prop}
    (hcommand : command ⦃ before ⦄) (hnext : ∀ a b c, before (a, b, c) → next a b c ⦃ after ⦄) :
    (do let (a, b, c) ← command; next a b c) ⦃ after ⦄ :=
  WP.spec_bind hcommand (fun ⟨a, b, c⟩ habc => hnext a b c habc)

theorem spec_with_eq {T : Type} (command : Result T) (P : T → Prop) (h : command ⦃ P ⦄) :
    command ⦃ result => command = ok result ∧ P result ⦄ := by
  obtain ⟨result, hrun, hp⟩ := exists_ok_of_spec h
  rw [hrun, spec_ok]
  exact ⟨rfl, hp⟩

def ClaimStorage (program : policy_invariant.InvariantProgram) (witness : policy_invariant.InvariantWitness) :
    opt.Opt policy_invariant.InvariantClaimGroup → Prop
  | .None => True
  | .Some group => ∃ B C, GroupResources (alloc.vec.Vec.deref program.state) group
      (alloc.vec.Vec.deref witness.proofs) B C

/-- These construction specifications are instantiated by source-syntax storage theorems.
They concern finite certificate memory and integer representation, not a financial domain. -/
structure ClaimConstructionStorage (program : policy_invariant.InvariantProgram)
    (witness : policy_invariant.InvariantWitness) : Prop where
  initial : policy_invariant.initial_claims program witness ⦃ result => ClaimStorage program witness result ⦄
  events : ∀ (index : Std.Usize), index.val < program.events.val.length →
    policy_invariant.event_claims program witness index ⦃ result => ClaimStorage program witness result ⦄

structure ProgramSourceResources (program : policy_invariant.InvariantProgram)
    (witness : policy_invariant.InvariantWitness) (B : Nat) : Prop where
  floor : QWF witness.positive_wealth_floor
  state_length : program.state.val.length < Usize.max
  invariant_length : witness.invariants.val.length + 1 < Usize.max
  initial_premise_capacity : program.initial.val.length + program.premises.val.length < Usize.max
  event_length : program.events.val.length < Usize.max
  event_wf : ∀ event ∈ program.events.val, TransitionWF event.transition
  maintenance_wf : ∀ event ∈ program.events.val, ∀ cash ∈ event.cash.val,
    InputsWF (alloc.vec.Vec.deref cash.required).val
  events : ∀ event ∈ program.events.val, EventSourceResources program witness event B

def InitialEstablished (program : policy_invariant.InvariantProgram)
    (witness : policy_invariant.InvariantWitness) : Prop :=
  0 < absQ witness.positive_wealth_floor ∧
  ∀ env, PolicyInterval.BoxContains (alloc.vec.Vec.deref program.bounds) env →
    ConstraintsHold program.state.val program.initial.val env →
    ConstraintsHold program.state.val program.premises.val env →
    ConstraintsHold program.state.val (invariantList program witness) env

def EventEstablished (program : policy_invariant.InvariantProgram)
    (witness : policy_invariant.InvariantWitness) (event : policy_invariant.InvariantEvent)
    (hwf : TransitionWF event.transition)
    (hm : ∀ cash ∈ event.cash.val, InputsWF (alloc.vec.Vec.deref cash.required).val) : Prop :=
  ∀ env, PolicyInterval.BoxContains (alloc.vec.Vec.deref program.bounds) env →
    ConstraintsHold program.state.val program.premises.val env →
    ConstraintsHold program.state.val (invariantList program witness) env →
    SourceConditions event env →
    ConstraintsHold program.state.val (invariantList program witness) (eventNext event hwf env) ∧
    ∀ (j : Nat) (hj : j < event.cash.val.length),
      CashMaintained event hwf (event.cash.val[j]'hj) (hm _ (List.getElem_mem hj)) env

theorem group_through_holds (state : Slice Std.Usize) (group : policy_invariant.InvariantClaimGroup)
    (hgroup : GroupThrough state group group.targets.val.length) (env : Std.Usize → ℚ)
    (hbox : PolicyInterval.BoxContains (alloc.vec.Vec.deref group.bounds) env)
    (hpremises : ConstraintsHold state.val group.premises.val env) :
    ConstraintsHold state.val group.targets.val env := by
  intro constraint hmem
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem
  apply hgroup j hj hj env hbox
  intro k hk
  apply hpremises
  unfold constraintAt
  rw [List.getD_eq_getElem _ _ hk]
  simp [alloc.vec.Vec.deref]

theorem initial_established (program : policy_invariant.InvariantProgram)
    (witness : policy_invariant.InvariantWitness) (group : policy_invariant.InvariantClaimGroup)
    (hinitial : InitialClaimsResult program witness (.Some group))
    (hgroup : GroupThrough (alloc.vec.Vec.deref program.state) group group.targets.val.length) :
    InitialEstablished program witness := by
  refine ⟨hinitial.1.2.2.2.2.1, ?_⟩
  intro env hbox hinitialSource hstructural
  have hholds := initial_group_established program witness group hinitial hgroup env hbox hinitialSource hstructural
  simpa only [hinitial.1.2.2.2.2.2.1, invariantList] using hholds

theorem event_established (program : policy_invariant.InvariantProgram)
    (witness : policy_invariant.InvariantWitness) (event : policy_invariant.InvariantEvent)
    (hwf : TransitionWF event.transition)
    (hm : ∀ cash ∈ event.cash.val, InputsWF (alloc.vec.Vec.deref cash.required).val)
    (group : policy_invariant.InvariantClaimGroup)
    (hclaims : EventClaimsResult program witness event hwf hm (.Some group))
    (hgroup : GroupThrough (alloc.vec.Vec.deref program.state) group group.targets.val.length) :
    EventEstablished program witness event hwf hm := by
  obtain ⟨invariants, hinvariants, hbounds, hpremises, htargets⟩ := hclaims
  have hinvariantList : invariants.val = invariantList program witness := hinvariants.2.2.2.2.2.1
  intro env hbox hstructural hinvariant hsource
  have hholds : ConstraintsHold program.state.val invariants.val env := by simpa only [hinvariantList] using hinvariant
  have htargetHold := group_through_holds (alloc.vec.Vec.deref program.state) group hgroup env
    (by simpa only [hbounds] using hbox)
    (by simpa [alloc.vec.Vec.deref] using (hpremises env).mpr ⟨hstructural, hholds, hsource⟩)
  have hout := htargets env (by simpa [alloc.vec.Vec.deref] using htargetHold) hholds
  simpa only [hinvariantList] using hout

def CheckedEvent (program : policy_invariant.InvariantProgram) (witness : policy_invariant.InvariantWitness)
    (index : Std.Usize) (event : policy_invariant.InvariantEvent) (hwf : TransitionWF event.transition)
    (hm : ∀ cash ∈ event.cash.val, InputsWF (alloc.vec.Vec.deref cash.required).val)
    (start : Std.Usize) : certificate.Verdict Std.Usize → Prop
  | .Rejected _ | .Refuted _ _ _ => True
  | .Established next => next.val ≤ witness.proofs.val.length ∧
      EventEstablished program witness event hwf hm ∧
      ∃ group, policy_invariant.event_claims program witness index = ok (.Some group) ∧
        next.val = start.val + group.targets.val.length

theorem check_event_claims_spec (program : policy_invariant.InvariantProgram)
    (witness : policy_invariant.InvariantWitness) (index : Std.Usize)
    (hi : index.val < program.events.val.length) (event : policy_invariant.InvariantEvent)
    (hevent : program.events.val[index.val]'hi = event) (hwf : TransitionWF event.transition)
    (hm : ∀ cash ∈ event.cash.val, InputsWF (alloc.vec.Vec.deref cash.required).val)
    (B : Nat) (hr : EventSourceResources program witness event B)
    (hstorage : policy_invariant.event_claims program witness index ⦃ result => ClaimStorage program witness result ⦄)
    (start : Std.Usize) :
    policy_invariant.check_event_claims program witness index start ⦃ result =>
      CheckedEvent program witness index event hwf hm start result ⦄ := by
  unfold policy_invariant.check_event_claims
  apply WP.spec_bind (spec_with_eq _ _ (PolicyStateCost.conjoin_spec _ _ _
    (event_claims_spec program witness index hi event hevent hwf hm B hr) hstorage))
  intro claims hclaims
  cases claims with
  | None => simp [CheckedEvent]
  | Some group =>
    obtain ⟨hrun, hclaims, C, D, hresources⟩ := hclaims
    apply spec_mono (check_claim_group_spec (alloc.vec.Vec.deref program.state) group
      (alloc.vec.Vec.deref witness.proofs) start C D hresources)
    intro verdict hchecked
    cases verdict with
    | Rejected reason => trivial
    | Refuted kind loc violation => trivial
    | Established next =>
      exact ⟨by simpa [alloc.vec.Vec.deref] using hchecked.2.1,
        event_established program witness event hwf hm group hclaims hchecked.2.2,
        group, hrun, hchecked.1⟩

def EventsEstablished (program : policy_invariant.InvariantProgram)
    (witness : policy_invariant.InvariantWitness) (B : Nat) (hr : ProgramSourceResources program witness B)
    (count : Nat) : Prop :=
  ∀ (index : Std.Usize) (hi : index.val < program.events.val.length), index.val < count →
    EventEstablished program witness (program.events.val[index.val]'hi)
      (hr.event_wf _ (List.getElem_mem hi)) (hr.maintenance_wf _ (List.getElem_mem hi))

def ClaimCounts (program : policy_invariant.InvariantProgram) (witness : policy_invariant.InvariantWitness)
    (count : Nat) (sizes : List Nat) : Prop :=
  sizes.length = count ∧ ∀ (index : Std.Usize), index.val < count →
    ∃ group, policy_invariant.event_claims program witness index = ok (.Some group) ∧
      group.targets.val.length = sizes.getD index.val 0

def CursorEstablished (program : policy_invariant.InvariantProgram) (witness : policy_invariant.InvariantWitness)
    (start next : Std.Usize) (count : Nat) : Prop :=
  ∃ sizes, ClaimCounts program witness count sizes ∧ next.val = start.val + sizes.sum

theorem cursor_extend (program : policy_invariant.InvariantProgram) (witness : policy_invariant.InvariantWitness)
    (start before after index : Std.Usize) (group : policy_invariant.InvariantClaimGroup)
    (hbefore : CursorEstablished program witness start before index.val)
    (hrun : policy_invariant.event_claims program witness index = ok (.Some group))
    (hafter : after.val = before.val + group.targets.val.length) :
    CursorEstablished program witness start after (index.val + 1) := by
  obtain ⟨sizes, hsizes, hcursor⟩ := hbefore
  refine ⟨sizes ++ [group.targets.val.length], ⟨by simp [hsizes.1], ?_⟩, ?_⟩
  · intro j hj
    by_cases heq : j.val = index.val
    · have hji : j = index := UScalar.eq_of_val_eq heq
      subst j
      refine ⟨group, hrun, ?_⟩
      simp [hsizes.1]
    · have hjold : j.val < index.val := by omega
      obtain ⟨previous, hprevious, hlength⟩ := hsizes.2 j hjold
      refine ⟨previous, hprevious, ?_⟩
      rw [List.getD_append _ _ _ _ (by rw [hsizes.1]; exact hjold)]
      exact hlength
  · simp only [List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
    omega

def ProgramLoopInvariant (program : policy_invariant.InvariantProgram)
    (witness : policy_invariant.InvariantWitness) (B : Nat) (hr : ProgramSourceResources program witness B)
    (start next index : Std.Usize) (status : certificate.Verdict Unit) (valid : Bool) : Prop :=
  index.val ≤ program.events.val.length ∧ next.val ≤ witness.proofs.val.length ∧
  (valid = true → status = .Established () ∧ EventsEstablished program witness B hr index.val ∧
    CursorEstablished program witness start next index.val) ∧
  (valid = false → status ≠ .Established ())

def ProgramLoopResult (program : policy_invariant.InvariantProgram)
    (witness : policy_invariant.InvariantWitness) (B : Nat) (hr : ProgramSourceResources program witness B)
    (start : Std.Usize) (result : Std.Usize × certificate.Verdict Unit × Bool) : Prop :=
  result.1.val ≤ witness.proofs.val.length ∧
  (result.2.2 = true → result.2.1 = .Established () ∧
    EventsEstablished program witness B hr program.events.val.length ∧
    CursorEstablished program witness start result.1 program.events.val.length) ∧
  (result.2.2 = false → result.2.1 ≠ .Established ())

theorem check_events_spec (program : policy_invariant.InvariantProgram)
    (witness : policy_invariant.InvariantWitness) (B : Nat) (hr : ProgramSourceResources program witness B)
    (hstorage : ClaimConstructionStorage program witness) (start : Std.Usize)
    (hstart : start.val ≤ witness.proofs.val.length) :
    policy_invariant.check_invariant_program_loop program.dimension program.state program.initial program.bounds
      program.premises program.events program.wealth witness.invariants witness.positive_wealth_floor witness.proofs
      start 0#usize (.Established ()) true ⦃ result => ProgramLoopResult program witness B hr start result ⦄ := by
  unfold policy_invariant.check_invariant_program_loop
  apply loop.spec_decr_nat
    (measure := fun s : Std.Usize × Std.Usize × certificate.Verdict Unit × Bool =>
      program.events.val.length - s.2.1.val)
    (inv := fun s : Std.Usize × Std.Usize × certificate.Verdict Unit × Bool =>
      ProgramLoopInvariant program witness B hr start s.1 s.2.1 s.2.2.1 s.2.2.2)
  · rintro ⟨next, i, status, valid⟩ ⟨hile, hnle, hactive, hinactive⟩
    dsimp only at *
    unfold policy_invariant.check_invariant_program_loop.body
    by_cases hlt : i < alloc.vec.Vec.len program.events
    · rw [ite_eq_left hlt]
      have hi : i.val < program.events.val.length := by simpa [alloc.vec.Vec.len] using hlt
      cases valid with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, spec_ok, ProgramLoopResult]
        exact ⟨hnle, by simp, fun _ => hinactive rfl⟩
      | true =>
        simp only [↓reduceIte]
        obtain ⟨hstatus, hevents, hcursor⟩ := hactive rfl
        rw [hstatus]
        apply WP.spec_bind (check_event_claims_spec program witness i hi (program.events.val[i.val]'hi) rfl
          (hr.event_wf _ (List.getElem_mem hi)) (hr.maintenance_wf _ (List.getElem_mem hi)) B
          (hr.events _ (List.getElem_mem hi)) (hstorage.events i hi) next)
        intro result hresult
        cases result with
        | Rejected reason =>
          simp only [ok_bind]
          apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by have := hr.event_length; simp; omega))
          intro i1 hi1
          have hi1v : i1.val = i.val + 1 := by simpa using hi1
          rw [spec_ok]
          dsimp only
          exact ⟨⟨by omega, hnle, by simp, by simp⟩, by omega⟩
        | Refuted kind loc violation =>
          simp only [ok_bind]
          apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by have := hr.event_length; simp; omega))
          intro i1 hi1
          have hi1v : i1.val = i.val + 1 := by simpa using hi1
          rw [spec_ok]
          dsimp only
          exact ⟨⟨by omega, hnle, by simp, by simp⟩, by omega⟩
        | Established checked =>
          obtain ⟨hchecked, hevent, group, hgroup, hlength⟩ := hresult
          simp only [ok_bind]
          apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by have := hr.event_length; simp; omega))
          intro i1 hi1
          have hi1v : i1.val = i.val + 1 := by simpa using hi1
          rw [spec_ok]
          dsimp only
          refine ⟨⟨by omega, hchecked, ?_, by simp⟩, by omega⟩
          intro _
          refine ⟨rfl, ?_, ?_⟩
          · intro j hj hjcount
            by_cases heq : j.val = i.val
            · have hji : j = i := UScalar.eq_of_val_eq heq
              subst j
              exact hevent
            · exact hevents j hj (by omega)
          · simpa only [hi1v] using cursor_extend program witness start next checked i group hcursor hgroup hlength
    · rw [ite_eq_right hlt, spec_ok]
      have hend : i.val = program.events.val.length := by
        have : ¬i.val < program.events.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      exact ⟨hnle, by simpa only [hend] using hactive, hinactive⟩
  · refine ⟨by simp, hstart, ?_, by simp⟩
    intro _
    refine ⟨rfl, by simp [EventsEstablished], ?_⟩
    exact ⟨[], ⟨by simp, by simp⟩, by simp⟩

def ProgramEstablished (program : policy_invariant.InvariantProgram)
    (witness : policy_invariant.InvariantWitness) (B : Nat) (hr : ProgramSourceResources program witness B) : Prop :=
  InitialEstablished program witness ∧ EventsEstablished program witness B hr program.events.val.length ∧
  ∃ sizes, ClaimCounts program witness program.events.val.length sizes ∧
    witness.proofs.val.length = (invariantList program witness).length + sizes.sum

/-- The actual whole-program verifier consumes exactly the original initial obligations
and every event's claims. No short witness, unused suffix, failed event or cash prefix can
return `Established`. -/
theorem check_invariant_program_spec (program : policy_invariant.InvariantProgram)
    (witness : policy_invariant.InvariantWitness) (B : Nat) (hr : ProgramSourceResources program witness B)
    (hstorage : ClaimConstructionStorage program witness) :
    policy_invariant.check_invariant_program program witness ⦃ result =>
      match result with
      | .Established _ => ProgramEstablished program witness B hr
      | .Rejected _ | .Refuted _ _ _ => True ⦄ := by
  unfold policy_invariant.check_invariant_program
  apply WP.spec_bind (PolicyStateCost.conjoin_spec _ _ _
    (initial_claims_spec program witness hr.floor hr.state_length hr.invariant_length hr.initial_premise_capacity)
    hstorage.initial)
  intro claims hclaims
  cases claims with
  | None => simp
  | Some group =>
    obtain ⟨hclaims, C, D, hresources⟩ := hclaims
    apply WP.spec_bind (check_claim_group_spec (alloc.vec.Vec.deref program.state) group
      (alloc.vec.Vec.deref witness.proofs) 0#usize C D hresources)
    intro result hresult
    cases result with
    | Rejected reason => simp
    | Refuted kind loc violation => simp
    | Established start =>
      have hinitial := initial_established program witness group hclaims hresult.2.2
      have hstart : start.val = (invariantList program witness).length := by
        have hcursor := hresult.1
        have htargets := hclaims.1.2.2.2.2.2.1
        simpa [htargets, invariantList] using hcursor
      apply bind_triple_spec (check_events_spec program witness B hr hstorage start
        (by simpa [alloc.vec.Vec.deref] using hresult.2.1))
      intro next status valid hloop
      dsimp only [ProgramLoopResult] at hloop
      dsimp only
      cases valid with
      | false =>
        cases status with
        | Rejected reason => simp
        | Refuted kind loc violation => simp
        | Established checked => cases checked; exact False.elim (hloop.2.2 rfl rfl)
      | true =>
        simp only [↓reduceIte]
        by_cases hbad : next != alloc.vec.Vec.len witness.proofs
        · rw [ite_eq_left hbad, spec_ok]
          trivial
        · rw [ite_eq_right hbad]
          obtain ⟨hstatus, hevents, sizes, hsizes, hcursor⟩ := hloop.2.1 rfl
          rw [hstatus, spec_ok]
          refine ⟨hinitial, hevents, sizes, hsizes, ?_⟩
          have hlength : next.val = witness.proofs.val.length := by simpa [alloc.vec.Vec.len] using hbad
          omega

end SemArb.Realization.PolicyProgramVerification
