import SemArb.Realization.PolicyMapEventClaims

/-! The joint checker consumes one proof stream along the actual native claim cursor.
An established result reaches Complete and consumes every proof. This trace theorem is
composed with the source-claim refinements, rather than assuming a supplied invariant. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000

namespace SemArb.Realization.PolicyMapVerification

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.PolicyInvariantProgram SemArb.Realization.PolicyProgramVerification

def GroupStorage (witness : policy_map_program.MapInvariantWitness)
    (group : policy_map.MapClaimGroup) : Prop :=
  ∃ B C, GroupResources (alloc.vec.Vec.deref group.state) group.claims
    (alloc.vec.Vec.deref witness.global.proofs) B C

def EmissionChecked (group : opt.Opt policy_map.MapClaimGroup) (count : Nat) : Prop :=
  match group with
  | .None => count = 0
  | .Some group => count = group.claims.targets.val.length ∧
      GroupThrough (alloc.vec.Vec.deref group.state) group.claims group.claims.targets.val.length

inductive CheckedTrace (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness) :
    policy_map_program.MapClaimCursor → Nat → Prop
  | start : CheckedTrace program maps witness .GlobalInitial 0
  | step {cursor : policy_map_program.MapClaimCursor} {count emitted : Nat}
      (before : CheckedTrace program maps witness cursor count)
      (output : policy_map_program.MapClaimStep)
      (executed : policy_map_program.map_claim_step program maps witness cursor = ok (.Some output))
      (checked : EmissionChecked output.group emitted) :
      CheckedTrace program maps witness output.next (count + emitted)

/-- Intermediate construction contracts concern only termination and representation.
The concrete source cursor supplies these from its finite declaration counts and syntax. -/
structure CursorStorage {Rank : Type} [WellFoundedRelation Rank] (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (rank : policy_map_program.MapClaimCursor → Rank) : Prop where
  validity : policy_map_program.map_program_valid program maps witness ⦃ fun _ => True ⦄
  steps : ∀ cursor, cursor ≠ .Complete →
    policy_map_program.map_claim_step program maps witness cursor ⦃ result => match result with
      | .None => True
      | .Some step => WellFoundedRelation.rel (rank step.next) (rank cursor) ∧
          match step.group with
          | .None => True
          | .Some group => GroupStorage witness group ⦄

def LoopInvariant (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (cursor : policy_map_program.MapClaimCursor) (next : Std.Usize)
    (status : certificate.Verdict Unit) (valid : Bool) : Prop :=
  next.val ≤ witness.global.proofs.val.length ∧
    (valid = true → status = .Established () ∧ CheckedTrace program maps witness cursor next.val) ∧
    (valid = false → ∀ checked, status ≠ .Established checked)

def LoopResult (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness) :
    policy_map_program.MapInvariantWitness × Std.Usize × certificate.Verdict Unit × Bool → Prop
  | (output, next, status, valid) => output = witness ∧
      (status = .Established () → valid = true ∧
        CheckedTrace program maps witness .Complete next.val ∧ next.val ≤ witness.global.proofs.val.length)

theorem body_not_complete (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (cursor : policy_map_program.MapClaimCursor) (next : Std.Usize)
    (status : certificate.Verdict Unit) (valid : Bool) (hcursor : cursor ≠ .Complete) :
    policy_map_program.check_map_program_loop.body program maps witness cursor next status valid =
      (if valid then do
        let step ← policy_map_program.map_claim_step program maps witness cursor
        match step with
        | .None => ok (ControlFlow.cont (cursor, next, certificate.Verdict.Rejected certificate.RejectReason.InvalidBasis, false))
        | .Some step => match step.group with
          | .None => ok (ControlFlow.cont (step.next, next, status, valid))
          | .Some group => do
            let result ← policy_invariant.check_claim_group (alloc.vec.Vec.deref group.state)
              group.claims (alloc.vec.Vec.deref witness.global.proofs) next
            match result with
            | .Established checked => ok (ControlFlow.cont (step.next, checked, status, valid))
            | .Refuted kind loc violation => ok (ControlFlow.cont (step.next, next, certificate.Verdict.Refuted kind loc violation, false))
            | .Rejected reason => ok (ControlFlow.cont (step.next, next, certificate.Verdict.Rejected reason, false))
      else ok (ControlFlow.done (witness, next, status, valid))) := by
  cases cursor <;> try contradiction
  all_goals rfl

theorem check_map_loop_spec {Rank : Type} [WellFoundedRelation Rank] (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (rank : policy_map_program.MapClaimCursor → Rank) (storage : CursorStorage program maps witness rank) :
    policy_map_program.check_map_program_loop .GlobalInitial program maps witness 0#usize (.Established ()) true
      ⦃ LoopResult program maps witness ⦄ := by
  unfold policy_map_program.check_map_program_loop
  apply loop.spec
    (measure := fun s : policy_map_program.MapClaimCursor × Std.Usize × certificate.Verdict Unit × Bool =>
      ((if s.2.2.2 then 1 else 0 : Nat), rank s.1))
    (inv := fun s : policy_map_program.MapClaimCursor × Std.Usize × certificate.Verdict Unit × Bool =>
      LoopInvariant program maps witness s.1 s.2.1 s.2.2.1 s.2.2.2)
  · rintro ⟨cursor, next, status, valid⟩ ⟨hnext, hactive, hinactive⟩
    dsimp only at *
    by_cases hcomplete : cursor = .Complete
    · subst cursor
      unfold policy_map_program.check_map_program_loop.body
      rw [spec_ok]
      refine ⟨rfl, ?_⟩
      intro hestablished
      cases valid with
      | false => exact False.elim (hinactive rfl () hestablished)
      | true => exact ⟨rfl, (hactive rfl).2, hnext⟩
    · rw [body_not_complete program maps witness cursor next status valid hcomplete]
      cases valid with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
        refine ⟨rfl, ?_⟩
        intro hestablished
        exact False.elim (hinactive rfl () hestablished)
      | true =>
        simp only [↓reduceIte]
        obtain ⟨rfl, htrace⟩ := hactive rfl
        apply WP.spec_bind (spec_with_eq (policy_map_program.map_claim_step program maps witness cursor) _
          (storage.steps cursor hcomplete))
        intro result hresult
        cases result with
        | None =>
          rw [spec_ok]
          dsimp only
          exact ⟨⟨hnext, by simp, by simp⟩, Prod.Lex.left _ _ (by change 0 < (1 : Nat); omega)⟩
        | Some step =>
          have hdecrease := hresult.2.1
          cases hgroup : step.group with
          | None =>
            simp only [hgroup, spec_ok]
            refine ⟨⟨hnext, ?_, by simp⟩, by exact Prod.Lex.right 1 hdecrease⟩
            intro _
            refine ⟨rfl, ?_⟩
            have ht := CheckedTrace.step htrace step hresult.1
              (show EmissionChecked step.group 0 by simp [EmissionChecked, hgroup])
            simpa using ht
          | Some group =>
            simp only [hgroup]
            obtain ⟨B, C, hr⟩ := (show GroupStorage witness group from by simpa only [hgroup] using hresult.2.2)
            apply WP.spec_bind (check_claim_group_spec (alloc.vec.Vec.deref group.state) group.claims
              (alloc.vec.Vec.deref witness.global.proofs) next B C hr)
            intro verdict hverdict
            cases verdict with
            | Established checked =>
              rw [spec_ok]
              dsimp only
              refine ⟨⟨?_, ?_, by simp⟩, by exact Prod.Lex.right 1 hdecrease⟩
              · simpa only [alloc.vec.Vec.deref, Slice.from_val] using hverdict.2.1
              · intro _
                refine ⟨rfl, ?_⟩
                have ht := CheckedTrace.step htrace step hresult.1
                  (show EmissionChecked step.group group.claims.targets.val.length from by
                    simpa only [EmissionChecked, hgroup, and_self, true_and] using
                      (show group.claims.targets.val.length = group.claims.targets.val.length ∧
                        GroupThrough (alloc.vec.Vec.deref group.state) group.claims group.claims.targets.val.length from
                        ⟨rfl, hverdict.2.2⟩))
                simpa only [hverdict.1] using ht
            | Refuted kind loc violation =>
              rw [spec_ok]
              dsimp only
              exact ⟨⟨hnext, by simp, by simp⟩, Prod.Lex.left _ _ (by change 0 < (1 : Nat); omega)⟩
            | Rejected reason =>
              rw [spec_ok]
              dsimp only
              exact ⟨⟨hnext, by simp, by simp⟩, Prod.Lex.left _ _ (by change 0 < (1 : Nat); omega)⟩
  · exact ⟨by simp, fun _ => ⟨rfl, CheckedTrace.start⟩, by simp⟩

def ProgramTraceEstablished (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness) : Prop :=
  policy_map_program.map_program_valid program maps witness = ok true ∧
    CheckedTrace program maps witness .Complete witness.global.proofs.val.length

/-- This is the executable checker's full stream, including map-cell, aggregate and frame
obligations. An early failure or an unused trailing proof cannot establish the program. -/
theorem check_map_program_trace_spec {Rank : Type} [WellFoundedRelation Rank] (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (rank : policy_map_program.MapClaimCursor → Rank) (storage : CursorStorage program maps witness rank) :
    policy_map_program.check_map_program program maps witness ⦃ verdict =>
      verdict = .Established () → ProgramTraceEstablished program maps witness ⦄ := by
  unfold policy_map_program.check_map_program
  apply WP.spec_bind (spec_with_eq (policy_map_program.map_program_valid program maps witness) _ storage.validity)
  intro valid hvalid
  cases valid with
  | false => simp
  | true =>
    simp only [↓reduceIte]
    apply WP.spec_bind (check_map_loop_spec program maps witness rank storage)
    rintro ⟨output, next, status, active⟩ ⟨houtput, hresult⟩
    subst output
    simp only [Aeneas.Std.uncurry]
    cases active with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      intro hestablished
      exact False.elim (Bool.false_ne_true (hresult hestablished).1)
    | true =>
      simp only [↓reduceIte]
      by_cases htrailing : next != alloc.vec.Vec.len witness.global.proofs
      · simp [htrailing]
      · rw [ite_eq_right htrailing, spec_ok]
        intro hestablished
        refine ⟨hvalid.1, ?_⟩
        have hcount : next.val = witness.global.proofs.val.length := by
          simpa [alloc.vec.Vec.len] using htrailing
        simpa only [hcount] using (hresult hestablished).2.1

end SemArb.Realization.PolicyMapVerification
