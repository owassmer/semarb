import S1.Consequences

/-!
# Port to Lean 4.36: statements changed only by Mathlib's `Set` representation

Mathlib v4.36 made `Set α` a one-field structure wrapping a predicate
(`Mathlib/Data/Set/Defs.lean`, `structure Set (α) where ofPred :: Mem : α → Prop`); before, `Set α`
was the definition `α → Prop`, so a predicate could stand where a set is expected. Each statement
below had to change from predicate form to set-builder or `∈` form for that reason alone. Beside
each change, a kernel-checked line that the new hypothesis or conclusion is the old proposition,
stated as it read before the change in s1-lab or the 4.12 tree. Each is the recorded exception to
the comparison of carried statements with their source.
-/

namespace PortChecks

/-- `S1.selectionExact`, hypothesis `complete` (S1/Consequences.lean, line 45). Before:
`needs ⊆ Closure dep roots`, which unfolded, with `Set X := X → Prop`, to the right side. -/
example {X : Type*} (dep : X → X → Prop) (roots needs : Set X) :
    (needs ⊆ {x | S1.Closure dep roots x}) ↔ ∀ ⦃a⦄, a ∈ needs → S1.Closure dep roots a :=
  Iff.rfl

end PortChecks
