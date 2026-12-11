import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Rat.Defs

/-!
# Simultaneous native map updates

Keys range over the original key type, including keys not present in the current snapshot.
Every lookup observes the same original map. A finite list of native updates may mention
one key several times; their increments add at that cell. Aggregate value counts that key
once, and its frame condition includes the changed global state.
-/

set_option autoImplicit false

namespace SemArb.World.PolicyMap

open scoped BigOperators

variable {Key Coordinate Global : Type*} [DecidableEq Key]

abbrev Values (Coordinate : Type*) := Coordinate → ℚ
abbrev State (Key Coordinate : Type*) := Key → Values Coordinate
abbrev Update (Key Coordinate : Type*) := Key × Values Coordinate

def increment (updates : List (Update Key Coordinate)) (key : Key) (coordinate : Coordinate) : ℚ :=
  (updates.map (fun update => if update.1 = key then update.2 coordinate else 0)).sum

def next (original : State Key Coordinate) (updates : List (Update Key Coordinate)) : State Key Coordinate :=
  fun key coordinate => original key coordinate + increment updates key coordinate

def sourceMap (cells : List (Key × Values Coordinate)) (default : Values Coordinate)
    (key : Key) : Values Coordinate :=
  match cells with
  | [] => default
  | (native, values) :: rest => if native = key then values else sourceMap rest default key

omit [DecidableEq Key] in
theorem original_lookup_alias (original : State Key Coordinate) (left right : Key)
    (same : left = right) : original left = original right := congrArg original same

theorem increment_nil (key : Key) (coordinate : Coordinate) :
    increment ([] : List (Update Key Coordinate)) key coordinate = 0 := by
  simp [increment]

theorem increment_cons (head : Update Key Coordinate) (rest : List (Update Key Coordinate))
    (key : Key) (coordinate : Coordinate) :
    increment (head :: rest) key coordinate =
      (if head.1 = key then head.2 coordinate else 0) + increment rest key coordinate := by
  simp [increment]

theorem increment_unselected (updates : List (Update Key Coordinate)) (key : Key)
    (absent : key ∉ updates.map Prod.fst) (coordinate : Coordinate) :
    increment updates key coordinate = 0 := by
  induction updates with
  | nil => simp [increment]
  | cons head rest ih =>
    have different : head.1 ≠ key := by
      intro equal
      apply absent
      simp [equal]
    have tail : key ∉ rest.map Prod.fst := by
      intro member
      exact absent (by simp [member])
    rw [increment_cons, ite_eq_right different, ih tail, add_zero]

theorem next_unselected (original : State Key Coordinate) (updates : List (Update Key Coordinate))
    (key : Key) (absent : key ∉ updates.map Prod.fst) : next original updates key = original key := by
  funext coordinate
  simp [next, increment_unselected updates key absent coordinate]

/-- Both equal-key updates use the same original lookup; there is no sequential readback. -/
theorem equal_key_increments (original : State Key Coordinate) (key : Key)
    (first second : Values Coordinate) (coordinate : Coordinate) :
    next original [(key, first), (key, second)] key coordinate =
      original key coordinate + first coordinate + second coordinate := by
  simp [next, increment, add_assoc]

/-- A retained source cell takes precedence over the licensed rule for absent keys. -/
theorem source_map_head (key : Key) (values default : Values Coordinate)
    (rest : List (Key × Values Coordinate)) :
    sourceMap ((key, values) :: rest) default key = values := by
  simp [sourceMap]

theorem source_map_default (cells : List (Key × Values Coordinate)) (default : Values Coordinate)
    (key : Key) (absent : key ∉ cells.map Prod.fst) : sourceMap cells default key = default := by
  induction cells with
  | nil => rfl
  | cons head rest ih =>
    have different : head.1 ≠ key := by
      intro equal
      exact absent (by simp [equal])
    have tail : key ∉ rest.map Prod.fst := by
      intro member
      exact absent (by simp [member])
    simpa [sourceMap, different] using ih tail

theorem source_map_member (cells : List (Key × Values Coordinate)) (default : Values Coordinate)
    (key : Key) (member : key ∈ cells.map Prod.fst) :
    ∃ cell ∈ cells, cell.1 = key ∧ sourceMap cells default key = cell.2 := by
  induction cells with
  | nil => simp at member
  | cons head rest ih =>
    by_cases same : head.1 = key
    · exact ⟨head, by simp, same, by simp [sourceMap, same]⟩
    · have tail : key ∈ rest.map Prod.fst := by
        simp only [List.map_cons, List.mem_cons] at member
        rcases member with equal | member
        · exact False.elim (same equal.symm)
        · exact member
      obtain ⟨cell, cell_mem, equal, value⟩ := ih tail
      exact ⟨cell, by simp [cell_mem], equal, by simpa [sourceMap, same] using value⟩

/-- A finite source inventory plus its actual absent-key rule covers the entire key type. -/
theorem source_map_invariant (cells : List (Key × Values Coordinate)) (default : Values Coordinate)
    (predicate : Key → Values Coordinate → Prop)
    (retained : ∀ cell ∈ cells, predicate cell.1 cell.2)
    (missing : ∀ key ∉ cells.map Prod.fst, predicate key default) :
    ∀ key, predicate key (sourceMap cells default key) := by
  intro key
  by_cases member : key ∈ cells.map Prod.fst
  · obtain ⟨cell, cell_mem, equal, value⟩ := source_map_member cells default key member
    rw [value]
    simpa [equal] using retained cell cell_mem
  · rw [source_map_default cells default key member]
    exact missing key member

/-- Selected-cell and arbitrary unequal-cell obligations preserve one universal map
predicate. The frame premise uses the successor GLOBAL state, not only map equality. -/
theorem event_invariant (original : State Key Coordinate) (updates : List (Update Key Coordinate))
    (before after : Global) (predicate : Global → Key → Values Coordinate → Prop)
    (initial : ∀ key, predicate before key (original key))
    (selected : ∀ update ∈ updates, predicate after update.1 (next original updates update.1))
    (frame : ∀ key ∉ updates.map Prod.fst,
      predicate before key (original key) → predicate after key (original key)) :
    ∀ key, predicate after key (next original updates key) := by
  intro key
  by_cases member : key ∈ updates.map Prod.fst
  · obtain ⟨update, update_mem, equal⟩ := List.mem_map.mp member
    simpa [equal] using selected update update_mem
  · rw [next_unselected original updates key member]
    exact frame key member (initial key)

omit [DecidableEq Key] in
/-- Aggregate correspondence is a sum over unique native keys. No unchanged cell may be
discarded until its contribution is proved unchanged under the full global successor. -/
theorem aggregate_change (owned touched : Finset Key) (included : touched ⊆ owned)
    (before after : Key → ℚ)
    (frame : ∀ key ∈ owned, key ∉ touched → after key = before key) :
    (∑ key ∈ owned, after key) - (∑ key ∈ owned, before key) =
      ∑ key ∈ touched, (after key - before key) := by
  rw [← Finset.sum_sub_distrib]
  symm
  apply Finset.sum_subset included
  intro key member absent
  rw [frame key member absent, sub_self]

omit [DecidableEq Key] in
/-- A full aggregate of nonnegative owned obligations covers any subset of those
obligations. The remainder is the other owned obligations, not available cash. -/
theorem aggregate_covers_subset (owned touched : Finset Key) (included : touched ⊆ owned)
    (contribution : Key → ℚ) (nonnegative : ∀ key ∈ owned, 0 ≤ contribution key) :
    0 ≤ (∑ key ∈ owned, contribution key) - (∑ key ∈ touched, contribution key) := by
  apply sub_nonneg.mpr
  exact Finset.sum_le_sum_of_subset_of_nonneg included (fun key member _ => nonnegative key member)

/-- A native lookup may introduce a key outside the finite owned support. Its certified
zero default contribution extends that support without changing the aggregate. -/
theorem aggregate_covers_new_keys (owned touched : Finset Key) (contribution : Key → ℚ)
    (nonnegative : ∀ key ∈ owned ∪ touched, 0 ≤ contribution key)
    (default_zero : ∀ key ∈ touched, key ∉ owned → contribution key = 0) :
    0 ≤ (∑ key ∈ owned, contribution key) - (∑ key ∈ touched, contribution key) := by
  have extended : (∑ key ∈ owned, contribution key) = ∑ key ∈ owned ∪ touched, contribution key := by
    apply Finset.sum_subset Finset.subset_union_left
    intro key member absent
    rcases Finset.mem_union.mp member with original | selected
    · exact False.elim (absent original)
    · exact default_zero key selected absent
  rw [extended]
  exact aggregate_covers_subset (owned ∪ touched) touched Finset.subset_union_right contribution nonnegative

end SemArb.World.PolicyMap
