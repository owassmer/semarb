import SemArb.Realization.PolicyMapAdmission
import SemArb.Realization.PolicyMapProgramResources
import SemArb.Realization.PolicyMapTrace

/-! The full executable map checker is composed from original source admission,
original syntax storage, and its actual claim cursor. No returned claim is supplied by
the theorem caller, and unsuccessful source admission cannot establish a program. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace SemArb.Realization.PolicyMapSoundness

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.PolicyOperator
open SemArb.Realization.PolicyMapAdmission SemArb.Realization.PolicyMapProgramResources
open SemArb.Realization.PolicyMapCursor SemArb.Realization.PolicyMapVerification
open SemArb.Realization.PolicyMapTrace

theorem admitted_source_shape (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (storage : AdmissionStorage program maps witness)
    (admitted : MapProgramEstablished program maps witness) : SourceShape program maps witness := by
  refine ⟨admitted.predicates_shape, admitted.events_shape, ?_, storage.declarations.maps_count,
    ?_, storage.declarations.initial_count, storage.declarations.aggregate_count, storage.accesses⟩
  · intro source member
    obtain ⟨index, inside, rfl⟩ := List.mem_iff_getElem.mp member
    have original : index < program.events.val.length := by simpa only [admitted.events_shape] using inside
    exact (admitted.events index inside original inside).shape
  · simpa only [admitted.events_shape] using storage.native_events

structure Established (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness) : Prop where
  admission : MapProgramEstablished program maps witness
  trace : ProgramTraceEstablished program maps witness
  claims : AllSourceClaims program maps witness

/-- Successful execution earns all source-layout facts and checks every emitted native
claim, with exact proof consumption. The only external premises are representation
capacities of the original source and proposed proof syntax. -/
theorem check_map_program_spec (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (admissionStorage : AdmissionStorage program maps witness)
    (sourceStorage : OriginalMapStorage program maps witness) :
    policy_map_program.check_map_program program maps witness ⦃ verdict =>
      verdict = .Established () → Established program maps witness ⦄ := by
  obtain ⟨valid, executed, admitted⟩ := exists_ok_of_spec
    (map_program_valid_spec program maps witness admissionStorage)
  cases valid with
  | false => simp only [policy_map_program.check_map_program, executed, ok_bind,
      Bool.false_eq_true, ↓reduceIte, spec_ok, reduceCtorEq, false_implies]
  | true =>
    have source := admitted rfl
    have shape := admitted_source_shape program maps witness admissionStorage source
    have cursor := original_cursor_storage program maps witness shape
      (constructor_storage program maps witness shape sourceStorage)
      (by rw [executed, spec_ok]; trivial)
    apply spec_mono (check_map_program_trace_spec program maps witness (cursorRank program maps) cursor)
    intro verdict checked accepted
    have trace := checked accepted
    exact ⟨source, trace, accepted_source_claims program maps witness trace⟩

end SemArb.Realization.PolicyMapSoundness
