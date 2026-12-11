import SemArb.Realization.PolicyMapCursor

/-! An accepted complete scan covers every actual reachable source constructor.
The proof follows the executable transition relation; neither a separate enumerator nor
an assumed collection of checked claims stands in for the native cursor. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace SemArb.Realization.PolicyMapTrace

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.PolicyInvariantProgram SemArb.Realization.PolicyProgramVerification
open SemArb.Realization.PolicyMapVerification SemArb.Realization.PolicyMapCursor

abbrev Cursor := policy_map_program.MapClaimCursor

inductive CheckedRun (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness) :
    Cursor → Cursor → Nat → Prop
  | done (cursor : Cursor) : CheckedRun program maps witness cursor cursor 0
  | step {cursor finish : Cursor} {emitted count : Nat}
      (output : policy_map_program.MapClaimStep)
      (executed : policy_map_program.map_claim_step program maps witness cursor = ok (.Some output))
      (checked : EmissionChecked output.group emitted)
      (rest : CheckedRun program maps witness output.next finish count) :
      CheckedRun program maps witness cursor finish (emitted + count)

theorem run_append (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    {start middle finish : Cursor} {left right : Nat}
    (first : CheckedRun program maps witness start middle left)
    (second : CheckedRun program maps witness middle finish right) :
    CheckedRun program maps witness start finish (left + right) := by
  induction first with
  | done => simpa using second
  | step output executed checked rest ih =>
    simpa only [Nat.add_assoc] using CheckedRun.step output executed checked (ih second)

theorem trace_run (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    {cursor : Cursor} {count : Nat} (trace : CheckedTrace program maps witness cursor count) :
    CheckedRun program maps witness .GlobalInitial cursor count := by
  induction trace with
  | start => exact .done .GlobalInitial
  | step before output executed checked ih =>
    apply run_append program maps witness ih
    simpa using CheckedRun.step output executed checked (CheckedRun.done output.next)

/-- A source cursor is reachable only by actual successful native steps. No proof or
economic conclusion appears in this relation. -/
inductive Prefix (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness) :
    Cursor → Cursor → Prop
  | same (cursor : Cursor) : Prefix program maps witness cursor cursor
  | step {cursor finish : Cursor} (output : policy_map_program.MapClaimStep)
      (executed : policy_map_program.map_claim_step program maps witness cursor = ok (.Some output))
      (rest : Prefix program maps witness output.next finish) :
      Prefix program maps witness cursor finish

theorem complete_has_no_step (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (output : policy_map_program.MapClaimStep) :
    policy_map_program.map_claim_step program maps witness .Complete ≠ ok (.Some output) := by
  simp [policy_map_program.map_claim_step]

theorem run_after_prefix (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    {start cursor : Cursor} {count : Nat}
    (path : Prefix program maps witness start cursor)
    (complete : CheckedRun program maps witness start .Complete count) :
    ∃ remaining, CheckedRun program maps witness cursor .Complete remaining := by
  induction path generalizing count with
  | same => exact ⟨count, complete⟩
  | step output executed rest ih =>
    cases complete with
    | done => exact False.elim (complete_has_no_step program maps witness output executed)
    | step actual hactual checked tail =>
      have equal : actual = output := by simpa only [hactual, Result.ok.injEq, opt.Opt.Some.injEq] using executed
      subst actual
      exact ih tail

def Reachable (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (cursor : Cursor) : Prop := Prefix program maps witness .GlobalInitial cursor

def AllSourceClaims (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness) : Prop :=
  ∀ cursor, Reachable program maps witness cursor →
    ∀ output, policy_map_program.map_claim_step program maps witness cursor = ok (.Some output) →
      ∃ count, EmissionChecked output.group count

theorem accepted_source_claims (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (accepted : ProgramTraceEstablished program maps witness) :
    AllSourceClaims program maps witness := by
  intro cursor reachable output executed
  obtain ⟨count, suffix⟩ := run_after_prefix program maps witness reachable
    (trace_run program maps witness accepted.2)
  cases suffix with
  | done => exact False.elim (complete_has_no_step program maps witness output executed)
  | @step _ _ emitted _ actual hactual checked tail =>
    have equal : actual = output := by simpa only [hactual, Result.ok.injEq, opt.Opt.Some.injEq] using executed
    subst actual
    exact ⟨emitted, checked⟩

/-- The executable checker establishes every target in every native group on its full
source path. The constructor refinements identify those targets with original global,
selected-cell, unequal-cell, initial and aggregate obligations. -/
theorem checked_source_group (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (accepted : ProgramTraceEstablished program maps witness)
    (cursor : Cursor) (reachable : Reachable program maps witness cursor)
    (output : policy_map_program.MapClaimStep)
    (executed : policy_map_program.map_claim_step program maps witness cursor = ok (.Some output))
    (group : policy_map.MapClaimGroup) (emitted : output.group = .Some group) :
    GroupThrough (alloc.vec.Vec.deref group.state) group.claims group.claims.targets.val.length := by
  obtain ⟨count, checked⟩ := accepted_source_claims program maps witness accepted cursor reachable output executed
  have holds : count = group.claims.targets.val.length ∧
      GroupThrough (alloc.vec.Vec.deref group.state) group.claims group.claims.targets.val.length := by
    simpa only [EmissionChecked, emitted] using checked
  exact holds.2

end SemArb.Realization.PolicyMapTrace
