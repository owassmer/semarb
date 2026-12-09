import SemArb.World.Act

/-!
# Act witnesses: tapes the permission of a use must refuse

Two traces a review elaborated as permitted under an earlier statement of `ActLog.PermittedAt` (the
review of `f418438`), each refuted here on the tape that witnessed it:

- an attempt at an act of a public origin, by a run that stated no scope at all, where the earlier
  statement asked a holding only of an act under a key;
- an attempt whose readiness reading, 400, precedes the reading its own tie was placed at, 500, on
  the tie's clock, by a run that carries the act's scope, where the earlier statement asked only
  that the reading be within the deadline.
-/

set_option autoImplicit false

namespace SemArb
namespace World
namespace ActWitnesses

private def instructionId : Digest :=
  ⟨List.replicate 32 11, List.length_replicate⟩

private def deadline : Deadline Unit := ⟨(), 1000⟩

/-- An instruction of a read, admitted at reading 100, whose effect does not outlive its sending. -/
private def instruction : Placed Unit Nat Unit :=
  ⟨⟨(), 100⟩, 1, .instruction instructionId deadline true false⟩

/-- Its tie, placed at reading 500 by run 1. -/
private def tie : Placed Unit Nat Unit :=
  ⟨⟨(), 500⟩, 1, .tie instructionId⟩

/-- Run 1's statement that it carries the one scope there is. -/
private def holding : Placed Unit Nat Unit :=
  ⟨⟨(), 50⟩, 1, .holding ()⟩

/-- Run 1's attempt, placed at reading 950, stating its readiness reading. -/
private def attempt (before : Int) : Placed Unit Nat Unit :=
  ⟨⟨(), 950⟩, 1, .attempt instructionId before⟩

private def noEnds : Unit → Unit → Bool := fun _ _ => false

/-- **A public use needs a holding.** A run that has stated no scope is permitted no attempt, whether
the act's origin authenticates anything or not. -/
theorem public_attempt_needs_a_holding :
    ¬ (ActLog.after noEnds [instruction, tie]).PermittedAt (fun _ => ()) (attempt 900)
      instructionId := by
  intro h
  have held := permitted_attempt_in_a_held_scope (fun _ => ()) _ (attempt 900) instructionId h
  have none_held : (ActLog.after noEnds [instruction, tie]).holds = [] := rfl
  rw [none_held] at held
  simp at held

/-- **A use is read after its tie.** Under a holding of the act's scope, an attempt that states a
readiness reading of 400 after a tie placed at 500, on the same clock, is not permitted. -/
theorem attempt_before_its_tie_is_not_permitted :
    ¬ (ActLog.after noEnds [holding, instruction, tie]).PermittedAt (fun _ => ()) (attempt 400)
      instructionId := by
  intro h
  have hacts : (ActLog.after noEnds [holding, instruction, tie]).acts instructionId =
      some ⟨deadline, .eligible, some 1, some 500, false⟩ := rfl
  obtain ⟨t, ht, hle⟩ :=
    permitted_attempt_read_after_its_tie (fun _ => ()) _ (attempt 400) instructionId _ hacts 400
      rfl h
  simp only [Option.some.injEq] at ht
  omega

end ActWitnesses
end World
end SemArb
