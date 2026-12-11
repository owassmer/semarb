import SemArb.Realization.PolicyMapClaims
import SemArb.Realization.PolicyMapSuccessor

/-! The initial map retains the issuer's exact key tuples and expression-valued amounts.
Its absent-key rule applies to every native key of the declared shape, including keys that
have never occurred in a retained snapshot. Original amounts remain in the original world
environment; the cell template does not turn an unobserved amount into a point value. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace SemArb.Realization.PolicyMapInitial

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.PolicyOperator
open SemArb.Realization.PolicyInvariant SemArb.Realization.PolicyExpression
open SemArb.Realization.PolicyEvent SemArb.Realization.PolicyState
open SemArb.Realization.PolicyMapCoordinates SemArb.Realization.PolicyMapSubstitution
open SemArb.Realization.PolicyMapClaims SemArb.Realization.PolicyMapSuccessor
open SemArb.Realization.PolicySubstitution SemArb.Realization.PolicyEventUpdate
open scoped BigOperators

attribute [local instance] Classical.propDecidable

def NativeKeyShape (schema : policy_map.MapSchema) (key : List ℚ) : Prop :=
  key.length = schema.key.val.length

noncomputable def initialCells (schema : policy_map.MapSchema) (env : Std.Usize → ℚ) :
    List (List ℚ × (Fin schema.values.val.length → ℚ)) :=
  schema.initial.val.map (fun cell =>
    (cell.key.val.map absQ, fun coordinate =>
      expressionValue (expressionAt cell.values.val coordinate.val) env))

noncomputable def initialDefault (schema : policy_map.MapSchema) :
    Fin schema.values.val.length → ℚ :=
  fun coordinate => absQ (schema.default_values.val.getD coordinate.val .Zero)

noncomputable def initialMap (schema : policy_map.MapSchema) (env : Std.Usize → ℚ) :
    List ℚ → (Fin schema.values.val.length → ℚ) :=
  World.PolicyMap.sourceMap (initialCells schema env) (initialDefault schema)

noncomputable def keyAt (key : List num.Q) (component : Nat) : ℚ :=
  absQ (key.getD component .Zero)

def KeyEqualPrefix (left right : List num.Q) (count : Nat) : Prop :=
  ∀ component, component < count → keyAt left component = keyAt right component

def KeyLessPrefix (left right : List num.Q) (count : Nat) : Prop :=
  ∃ component, component < count ∧ KeyEqualPrefix left right component ∧
    keyAt left component < keyAt right component

def KeyLess (left right : List num.Q) : Prop :=
  left.length = right.length ∧ KeyLessPrefix left right left.length

def KeyOrderPrefix (left right : List num.Q) (count : Nat) : num.Cmp → Prop
  | .Equal => KeyEqualPrefix left right count
  | .Less => KeyLessPrefix left right count
  | .Greater => KeyLessPrefix right left count

theorem key_equal_prefix_symm (left right : List num.Q) (count : Nat)
    (same : KeyEqualPrefix left right count) : KeyEqualPrefix right left count := by
  intro component hc
  exact (same component hc).symm

theorem key_less_prefix_mono (left right : List num.Q) (before after : Nat)
    (le : before ≤ after) (less : KeyLessPrefix left right before) :
    KeyLessPrefix left right after := by
  obtain ⟨component, hc, equal, smaller⟩ := less
  exact ⟨component, by omega, equal, smaller⟩

theorem key_equal_not_less (left right : List num.Q) (count : Nat)
    (same : KeyEqualPrefix left right count) : ¬KeyLessPrefix left right count := by
  rintro ⟨component, hc, _, smaller⟩
  exact (lt_irrefl _ : ¬keyAt left component < keyAt left component)
    (by simpa only [← same component hc] using smaller)

theorem key_less_prefix_asymm (left right : List num.Q) (n m : Nat)
    (less : KeyLessPrefix left right n) : ¬KeyLessPrefix right left m := by
  obtain ⟨i, _, before, first⟩ := less
  rintro ⟨j, _, reverseBefore, reverseFirst⟩
  rcases lt_trichotomy i j with hij | hij | hij
  · have same := reverseBefore i hij
    exact (lt_irrefl _ : ¬keyAt left i < keyAt left i) (by simpa only [same] using first)
  · subst j
    exact (not_lt_of_ge (le_of_lt first)) reverseFirst
  · have same := before j hij
    exact (lt_irrefl _ : ¬keyAt right j < keyAt right j) (by simpa only [same] using reverseFirst)

theorem key_order_step (left right : List num.Q) (count : Nat) (order : num.Cmp)
    (before : KeyEqualPrefix left right count)
    (next : cmpRel order (keyAt left count) (keyAt right count)) :
    KeyOrderPrefix left right (count + 1) order := by
  cases order with
  | Equal =>
    intro component hc
    by_cases same : component = count
    · simpa only [same, cmpRel] using next
    · exact before component (by omega)
  | Less => exact ⟨count, by omega, before, next⟩
  | Greater => exact ⟨count, by omega, key_equal_prefix_symm _ _ _ before, next⟩

theorem key_less_loop_spec (left right : Slice num.Q)
    (same_length : left.val.length = right.val.length)
    (hwfl : ∀ value ∈ left.val, QWF value) (hwfr : ∀ value ∈ right.val, QWF value)
    (hcapacity : left.val.length < Usize.max)
    (hlimbs : ∀ a ∈ left.val, ∀ b ∈ right.val, qLimbs a + qLimbs b < Usize.max) :
    policy_map.key_less_loop left right 0#usize .Equal ⦃ order =>
      KeyOrderPrefix left.val right.val left.val.length order ⦄ := by
  unfold policy_map.key_less_loop
  apply loop.spec_decr_nat
    (measure := fun s : Std.Usize × num.Cmp => left.val.length - s.1.val)
    (inv := fun s => s.1.val ≤ left.val.length ∧
      KeyOrderPrefix left.val right.val s.1.val s.2)
  · rintro ⟨index, order⟩ ⟨hile, hbefore⟩
    dsimp only at *
    unfold policy_map.key_less_loop.body
    by_cases hlt : index < Slice.len left
    · rw [ite_eq_left hlt]
      have hi : index.val < left.val.length := by simpa [Slice.len] using hlt
      have hir : index.val < right.val.length := by omega
      cases order with
      | Less =>
        simp only [ok_bind, Bool.false_eq_true, ↓reduceIte, spec_ok]
        exact key_less_prefix_mono _ _ _ _ hile hbefore
      | Greater =>
        simp only [ok_bind, Bool.false_eq_true, ↓reduceIte, spec_ok]
        exact key_less_prefix_mono _ _ _ _ hile hbefore
      | Equal =>
        simp only [ok_bind, ↓reduceIte]
        rw [eq_ok_of_spec_eq (Slice.index_usize_spec left index hi), ok_bind,
          eq_ok_of_spec_eq (Slice.index_usize_spec right index hir), ok_bind]
        apply WP.spec_bind (q_compare_spec _ _ (hwfl _ (List.getElem_mem hi))
          (hwfr _ (List.getElem_mem hir))
          (hlimbs _ (List.getElem_mem hi) _ (List.getElem_mem hir)))
        intro nextOrder hnextOrder
        apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
        intro next hnext
        have hv : next.val = index.val + 1 := by simpa using hnext
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [hv]
        apply key_order_step _ _ _ _ hbefore
        simpa only [keyAt, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hir] using hnextOrder
    · rw [ite_eq_right hlt, spec_ok]
      have hend : index.val = left.val.length := by
        have : ¬index.val < left.val.length := by simpa [Slice.len] using hlt
        omega
      simpa only [hend] using hbefore
  · simp [KeyOrderPrefix, KeyEqualPrefix]

theorem key_less_spec (left right : Slice num.Q)
    (hwfl : ∀ value ∈ left.val, QWF value) (hwfr : ∀ value ∈ right.val, QWF value)
    (hcapacity : left.val.length < Usize.max)
    (hlimbs : ∀ a ∈ left.val, ∀ b ∈ right.val, qLimbs a + qLimbs b < Usize.max) :
    policy_map.key_less left right ⦃ result => result = true ↔ KeyLess left.val right.val ⦄ := by
  unfold policy_map.key_less
  by_cases same : left.val.length = right.val.length
  · have hsame : Slice.len left = Slice.len right := by
      apply UScalar.eq_of_val_eq
      simpa [Slice.len] using same
    rw [ite_eq_right (by simp [hsame])]
    apply WP.spec_bind (key_less_loop_spec left right same hwfl hwfr hcapacity hlimbs)
    intro order horder
    cases order with
    | Less => simpa only [spec_ok, KeyLess, same, true_and, true_iff, KeyOrderPrefix] using horder
    | Greater =>
      simp only [spec_ok, Bool.false_eq_true, KeyLess, same, true_and, false_iff]
      exact key_less_prefix_asymm right.val left.val _ _ horder
    | Equal =>
      simp only [spec_ok, Bool.false_eq_true, KeyLess, same, true_and, false_iff]
      simpa only [same] using key_equal_not_less left.val right.val left.val.length horder
  · have different : Slice.len left ≠ Slice.len right := by
      intro equal
      apply same
      simpa [Slice.len] using congrArg UScalar.val equal
    simp [different, KeyLess, same]

theorem key_less_trans (left middle right : List num.Q)
    (first : KeyLess left middle) (second : KeyLess middle right) : KeyLess left right := by
  refine ⟨first.1.trans second.1, ?_⟩
  obtain ⟨i, hi, before, smaller⟩ := first.2
  obtain ⟨j, hj, after, later⟩ := second.2
  rcases lt_trichotomy i j with hij | hij | hij
  · refine ⟨i, hi, ?_, ?_⟩
    · intro component hc
      exact (before component hc).trans (after component (by omega))
    · simpa only [after i hij] using smaller
  · subst j
    refine ⟨i, hi, ?_, smaller.trans later⟩
    intro component hc
    exact (before component hc).trans (after component hc)
  · refine ⟨j, by omega, ?_, ?_⟩
    · intro component hc
      exact (before component (by omega)).trans (after component hc)
    · simpa only [← before j hij] using later

theorem key_less_native_distinct (left right : List num.Q) (less : KeyLess left right) :
    left.map absQ ≠ right.map absQ := by
  intro same
  apply key_equal_not_less left right left.length ?_ less.2
  intro component hc
  have hr : component < right.length := by simpa only [← less.1] using hc
  have equal := congrArg (fun values : List ℚ => values.getD component 0) same
  simpa only [keyAt, List.getD_eq_getElem _ _ hc, List.getD_eq_getElem _ _ hr,
    List.getD_eq_getElem _ _ (by simpa using hc : component < (left.map absQ).length),
    List.getD_eq_getElem _ _ (by simpa using hr : component < (right.map absQ).length),
    List.getElem_map] using equal

def initialCellAt (cells : List policy_map.MapCell) (index : Nat) : policy_map.MapCell :=
  cells.getD index ⟨alloc.vec.Vec.new num.Q, alloc.vec.Vec.new Expression⟩

def InitialRow (keyWidth valueWidth : Nat) (cells : List policy_map.MapCell) (index : Nat) : Prop :=
  (initialCellAt cells index).key.val.length = keyWidth ∧
  (initialCellAt cells index).values.val.length = valueWidth ∧
  (index = 0 ∨ KeyLess (initialCellAt cells (index - 1)).key.val (initialCellAt cells index).key.val)

def InitialPrefix (keyWidth valueWidth : Nat) (cells : List policy_map.MapCell) (count : Nat) : Prop :=
  ∀ index, index < count → InitialRow keyWidth valueWidth cells index

def InitialValid (schema : policy_map.MapSchema) : Prop :=
  schema.key.val ≠ [] ∧ schema.values.val ≠ [] ∧
  schema.default_values.val.length = schema.values.val.length ∧
  InitialPrefix schema.key.val.length schema.values.val.length schema.initial.val schema.initial.val.length

theorem initial_prefix_succ (keyWidth valueWidth : Nat) (cells : List policy_map.MapCell) (count : Nat) :
    InitialPrefix keyWidth valueWidth cells (count + 1) ↔
      InitialPrefix keyWidth valueWidth cells count ∧ InitialRow keyWidth valueWidth cells count := by
  constructor
  · intro before
    exact ⟨fun index hi => before index (by omega), before count (by omega)⟩
  · rintro ⟨before, last⟩ index hi
    by_cases equal : index = count
    · simpa only [equal] using last
    · exact before index (by omega)

theorem initial_prefix_mono (keyWidth valueWidth : Nat) (cells : List policy_map.MapCell)
    (before after : Nat) (le : before ≤ after)
    (all : InitialPrefix keyWidth valueWidth cells after) : InitialPrefix keyWidth valueWidth cells before :=
  fun index hi => all index (by omega)

theorem vector_length_equal {α β : Type} (left : alloc.vec.Vec α) (right : alloc.vec.Vec β) :
    alloc.vec.Vec.len left = alloc.vec.Vec.len right ↔ left.val.length = right.val.length := by
  constructor
  · intro equal
    simpa [alloc.vec.Vec.len] using congrArg UScalar.val equal
  · intro equal
    apply UScalar.eq_of_val_eq
    simpa [alloc.vec.Vec.len] using equal

theorem initial_valid_loop_spec (key values : alloc.vec.Vec Std.Usize)
    (cells : alloc.vec.Vec policy_map.MapCell)
    (hcapacity : cells.val.length < Usize.max)
    (hkeycap : ∀ cell ∈ cells.val, cell.key.val.length < Usize.max)
    (hwf : ∀ cell ∈ cells.val, ∀ value ∈ cell.key.val, QWF value)
    (hlimbs : ∀ left ∈ cells.val, ∀ right ∈ cells.val,
      ∀ a ∈ left.key.val, ∀ b ∈ right.key.val, qLimbs a + qLimbs b < Usize.max) :
    policy_map.map_initial_valid_loop key values cells 0#usize true ⦃ result => result = true ↔
      InitialPrefix key.val.length values.val.length cells.val cells.val.length ⦄ := by
  unfold policy_map.map_initial_valid_loop
  apply loop.spec_decr_nat
    (measure := fun s : Std.Usize × Bool => cells.val.length - s.1.val)
    (inv := fun s : Std.Usize × Bool => s.1.val ≤ cells.val.length ∧
      (s.2 = true ↔ InitialPrefix key.val.length values.val.length cells.val s.1.val))
  · rintro ⟨index, valid⟩ ⟨hile, hvalid⟩
    dsimp only at *
    unfold policy_map.map_initial_valid_loop.body
    by_cases hlt : index < alloc.vec.Vec.len cells
    · rw [ite_eq_left hlt]
      have hi : index.val < cells.val.length := by simpa [alloc.vec.Vec.len] using hlt
      cases valid with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, spec_ok, false_iff]
        intro all
        exact Bool.false_ne_true (hvalid.mpr (initial_prefix_mono _ _ _ _ _ hile all))
      | true =>
        simp only [↓reduceIte, alloc.vec.Vec.index_slice_index]
        rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec cells index hi), ok_bind]
        have hbefore := hvalid.mp rfl
        have orderSpec :
            (if index = 0#usize then ok true else do
              let previous ← index - 1#usize
              let cell ← alloc.vec.Vec.index_usize cells previous
              policy_map.key_less (alloc.vec.Vec.deref cell.key)
                (alloc.vec.Vec.deref (cells.val[index.val]'hi).key))
              ⦃ ordered => ordered = true ↔ index.val = 0 ∨
                KeyLess (initialCellAt cells.val (index.val - 1)).key.val (cells.val[index.val]'hi).key.val ⦄ := by
          by_cases hz : index = 0#usize
          · rw [ite_eq_left hz, spec_ok]
            have hzv : index.val = 0 := by simpa using congrArg UScalar.val hz
            simp [hzv]
          · rw [ite_eq_right hz]
            have hzv : index.val ≠ 0 := by
              intro zero
              apply hz
              apply UScalar.eq_of_val_eq
              simpa using zero
            apply WP.spec_bind (Usize.sub_spec (x := index) (y := 1#usize) (by simp; omega))
            intro previous hp
            have hpv : previous.val = index.val - 1 := by simpa using hp.1
            have hpindex : previous.val < cells.val.length := by omega
            rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec cells previous hpindex), ok_bind]
            apply spec_mono (key_less_spec
              (alloc.vec.Vec.deref (cells.val[previous.val]'hpindex).key)
              (alloc.vec.Vec.deref (cells.val[index.val]'hi).key)
              (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hwf _ (List.getElem_mem hpindex))
              (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hwf _ (List.getElem_mem hi))
              (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hkeycap _ (List.getElem_mem hpindex))
              (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using
                hlimbs _ (List.getElem_mem hpindex) _ (List.getElem_mem hi)))
            intro ordered ho
            simpa only [hzv, false_or, initialCellAt, ← hpv,
              List.getD_eq_getElem _ _ hpindex, alloc.vec.Vec.deref, Slice.from_val] using ho
        apply WP.spec_bind orderSpec
        intro ordered hordered
        apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
        intro next hn
        have hv : next.val = index.val + 1 := by simpa using hn
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [hv, initial_prefix_succ]
        simp only [Bool.and_eq_true, decide_eq_true_eq, vector_length_equal, hbefore, true_and, hordered,
          InitialRow, initialCellAt, List.getD_eq_getElem _ _ hi, and_assoc]
    · rw [ite_eq_right hlt, spec_ok]
      have hend : index.val = cells.val.length := by
        have : ¬index.val < cells.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      simpa only [hend] using hvalid
  · simp [InitialPrefix]

theorem map_initial_valid_spec (schema : policy_map.MapSchema)
    (hcapacity : schema.initial.val.length < Usize.max)
    (hkeycap : ∀ cell ∈ schema.initial.val, cell.key.val.length < Usize.max)
    (hwf : ∀ cell ∈ schema.initial.val, ∀ value ∈ cell.key.val, QWF value)
    (hlimbs : ∀ left ∈ schema.initial.val, ∀ right ∈ schema.initial.val,
      ∀ a ∈ left.key.val, ∀ b ∈ right.key.val, qLimbs a + qLimbs b < Usize.max) :
    policy_map.map_initial_valid schema ⦃ result => result = true ↔ InitialValid schema ⦄ := by
  unfold policy_map.map_initial_valid
  simp only [alloc.vec.Vec.is_empty, ok_bind]
  by_cases hkey : schema.key.val = []
  · simp [hkey, InitialValid]
  · have hklen : schema.key.val.length ≠ 0 := Nat.ne_of_gt (List.length_pos_iff.mpr hkey)
    simp only [hklen, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hvalues : schema.values.val = []
    · simp [hvalues, InitialValid]
    · have hvlen : schema.values.val.length ≠ 0 := Nat.ne_of_gt (List.length_pos_iff.mpr hvalues)
      simp only [hvlen, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hbad : alloc.vec.Vec.len schema.default_values != alloc.vec.Vec.len schema.values
      · have hdifferent : schema.default_values.val.length ≠ schema.values.val.length := by
          simpa [alloc.vec.Vec.len] using hbad
        simp [hbad, InitialValid, hdifferent]
      · rw [ite_eq_right hbad]
        have hequal : schema.default_values.val.length = schema.values.val.length := by
          simpa [alloc.vec.Vec.len] using hbad
        apply spec_mono (initial_valid_loop_spec schema.key schema.values schema.initial
          hcapacity hkeycap hwf hlimbs)
        intro result hr
        simpa [InitialValid, hkey, hvalues, hequal] using hr

theorem initial_prefix_ordered (keyWidth valueWidth : Nat) (cells : List policy_map.MapCell)
    (complete : InitialPrefix keyWidth valueWidth cells cells.length)
    (left right : Nat) (ordered : left < right) (hright : right < cells.length) :
    KeyLess (initialCellAt cells left).key.val (initialCellAt cells right).key.val := by
  induction right generalizing left with
  | zero => omega
  | succ right ih =>
    have adjacent := (complete (right + 1) hright).2.2
    have last : KeyLess (initialCellAt cells right).key.val (initialCellAt cells (right + 1)).key.val := by
      simpa only [Nat.succ_ne_zero, false_or, Nat.add_sub_cancel] using adjacent
    by_cases same : left = right
    · simpa only [same] using last
    · exact key_less_trans _ _ _ (ih left (by omega) (by omega)) last

def initialKeys (schema : policy_map.MapSchema) : List (List ℚ) :=
  schema.initial.val.map (fun cell => cell.key.val.map absQ)

/-- The checker rejects repeated native keys, even when their rational encodings differ. -/
theorem initial_keys_nodup (schema : policy_map.MapSchema) (valid : InitialValid schema) :
    (initialKeys schema).Nodup := by
  apply List.nodup_iff_pairwise_ne.mpr
  rw [List.pairwise_iff_getElem]
  intro left right hl hr ordered
  have hleft : left < schema.initial.val.length := by simpa only [initialKeys, List.length_map] using hl
  have hright : right < schema.initial.val.length := by simpa only [initialKeys, List.length_map] using hr
  have less := initial_prefix_ordered _ _ _ valid.2.2.2 left right ordered hright
  simpa only [initialKeys, List.getElem_map, initialCellAt,
    List.getD_eq_getElem _ _ hleft, List.getD_eq_getElem _ _ hright] using key_less_native_distinct _ _ less

theorem initial_keys_shape (schema : policy_map.MapSchema) (valid : InitialValid schema)
    (key : List ℚ) (member : key ∈ initialKeys schema) : NativeKeyShape schema key := by
  obtain ⟨cell, hcell, rfl⟩ := List.mem_map.mp member
  obtain ⟨index, hi, rfl⟩ := List.mem_iff_getElem.mp hcell
  have shape := (valid.2.2.2 index hi).1
  simpa only [NativeKeyShape, List.length_map, initialCellAt,
    List.getD_eq_getElem _ _ hi] using shape

theorem constants_spec (values : Slice num.Q) (hcap : values.val.length < Usize.max) :
    policy_map.constants values ⦃ output =>
      output.val = values.val.map (amount.ScalarExpr.Const : num.Q → Expression) ⦄ := by
  unfold policy_map.constants policy_map.constants_loop
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec Expression × Std.Usize => values.val.length - s.2.val)
    (inv := fun s => s.2.val ≤ values.val.length ∧
      s.1.val = (values.val.take s.2.val).map amount.ScalarExpr.Const)
  · rintro ⟨current, index⟩ ⟨hile, hcurrent⟩
    dsimp only at *
    unfold policy_map.constants_loop.body
    by_cases hlt : index < Slice.len values
    · rw [ite_eq_left hlt]
      have hi : index.val < values.val.length := by simpa [Slice.len] using hlt
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec values index hi)]
      simp only [ok_bind, constant_expression_eq]
      have hlength : current.val.length = index.val := by
        simp only [hcurrent, List.length_map, List.length_take, Nat.min_eq_left hile]
      apply WP.spec_bind (alloc.vec.Vec.push_spec current (.Const (values.val[index.val]'hi))
        (by omega))
      intro next hnext
      apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
      intro index1 hindex1
      have hv : index1.val = index.val + 1 := by simpa using hindex1
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      simp only [hnext, hcurrent, hv, List.take_succ_eq_append_getElem hi,
        List.map_append, List.map_singleton]
    · rw [ite_eq_right hlt, spec_ok]
      have hend : index.val = values.val.length := by
        have : ¬index.val < values.val.length := by simpa [Slice.len] using hlt
        omega
      simpa only [hend, List.take_length] using hcurrent
  · simp

theorem initial_key_inputs_spec (schema : policy_map.MapSchema)
    (hcap : schema.key.val.length < Usize.max) :
    policy_map.map_initial_predicate_loop schema (alloc.vec.Vec.new Expression) 0#usize
      ⦃ output => output.1 = schema.key ∧ output.2.1 = schema.values ∧
        output.2.2.1 = schema.initial ∧ output.2.2.2.1 = schema.default_values ∧
        output.2.2.2.2.val = schema.key.val.map amount.ScalarExpr.Input ⦄ := by
  unfold policy_map.map_initial_predicate_loop
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec Expression × Std.Usize => schema.key.val.length - s.2.val)
    (inv := fun s => s.2.val ≤ schema.key.val.length ∧
      s.1.val = (schema.key.val.take s.2.val).map amount.ScalarExpr.Input)
  · rintro ⟨current, index⟩ ⟨hile, hcurrent⟩
    dsimp only at *
    unfold policy_map.map_initial_predicate_loop.body
    by_cases hlt : index < alloc.vec.Vec.len schema.key
    · rw [ite_eq_left hlt]
      have hi : index.val < schema.key.val.length := by simpa [alloc.vec.Vec.len] using hlt
      simp only [alloc.vec.Vec.index_slice_index]
      rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec schema.key index hi)]
      simp only [ok_bind, input_eq]
      have hlength : current.val.length = index.val := by
        simp only [hcurrent, List.length_map, List.length_take, Nat.min_eq_left hile]
      apply WP.spec_bind (alloc.vec.Vec.push_spec current (.Input (schema.key.val[index.val]'hi))
        (by omega))
      intro next hnext
      apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
      intro index1 hindex1
      have hv : index1.val = index.val + 1 := by simpa using hindex1
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      simp only [hnext, hcurrent, hv, List.take_succ_eq_append_getElem hi,
        List.map_append, List.map_singleton]
    · rw [ite_eq_right hlt, spec_ok]
      have hend : index.val = schema.key.val.length := by
        have : ¬index.val < schema.key.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      exact ⟨rfl, rfl, rfl, rfl, by simpa only [hend, List.take_length] using hcurrent⟩
  · simp

def InitialSelectionValid (schema : policy_map.MapSchema) : opt.Opt Std.Usize → Prop
  | .None => True
  | .Some index => index.val < schema.initial.val.length

def initialKeyExpressions (schema : policy_map.MapSchema) : opt.Opt Std.Usize → List Expression
  | .None => schema.key.val.map amount.ScalarExpr.Input
  | .Some index => (initialCellAt schema.initial.val index.val).key.val.map amount.ScalarExpr.Const

def initialValueExpressions (schema : policy_map.MapSchema) : opt.Opt Std.Usize → List Expression
  | .None => schema.default_values.val.map amount.ScalarExpr.Const
  | .Some index => (initialCellAt schema.initial.val index.val).values.val

def InitialSourceWF (schema : policy_map.MapSchema) : Prop :=
  (∀ value ∈ schema.default_values.val, QWF value) ∧
  ∀ cell ∈ schema.initial.val,
    (∀ value ∈ cell.key.val, QWF value) ∧ InputsWF cell.values.val

theorem constant_inputs_wf (values : List num.Q) (hwf : ∀ value ∈ values, QWF value) :
    InputsWF (values.map amount.ScalarExpr.Const) := by
  intro expression member
  obtain ⟨value, hv, rfl⟩ := List.mem_map.mp member
  exact hwf value hv

theorem initial_selection_shape (schema : policy_map.MapSchema) (selected : opt.Opt Std.Usize)
    (valid : InitialValid schema) (selection : InitialSelectionValid schema selected) :
    (initialKeyExpressions schema selected).length = schema.key.val.length ∧
    (initialValueExpressions schema selected).length = schema.values.val.length := by
  cases selected with
  | None =>
    simp only [initialKeyExpressions, initialValueExpressions, List.length_map]
    exact ⟨trivial, valid.2.2.1⟩
  | Some index =>
    have row := valid.2.2.2 index.val selection
    simpa only [initialKeyExpressions, initialValueExpressions, List.length_map] using And.intro row.1 row.2.1

theorem initial_selection_wf (schema : policy_map.MapSchema) (selected : opt.Opt Std.Usize)
    (hwf : InitialSourceWF schema) (selection : InitialSelectionValid schema selected) :
    InputsWF (initialKeyExpressions schema selected) ∧ InputsWF (initialValueExpressions schema selected) := by
  cases selected with
  | None =>
    refine ⟨?_, constant_inputs_wf schema.default_values.val hwf.1⟩
    intro expression member
    obtain ⟨coordinate, _, rfl⟩ := List.mem_map.mp member
    trivial
  | Some index =>
    have source := hwf.2 _ (List.getElem_mem selection)
    simpa only [initialKeyExpressions, initialValueExpressions, initialCellAt,
      List.getD_eq_getElem _ _ selection] using
      And.intro (constant_inputs_wf _ source.1) source.2

noncomputable def boundInitialEnvironment (dimension : Std.Usize) (schema : policy_map.MapSchema)
    (key values : List Expression) (env : Std.Usize → ℚ) : Std.Usize → ℚ :=
  cellEnvironment schema (fun component => expressionValue (expressionAt key component) env)
    (fun component => expressionValue (expressionAt values component) env) (dimensionEnvironment dimension env)

noncomputable def initialEnvironment (dimension : Std.Usize) (schema : policy_map.MapSchema)
    (selected : opt.Opt Std.Usize) (env : Std.Usize → ℚ) : Std.Usize → ℚ :=
  boundInitialEnvironment dimension schema (initialKeyExpressions schema selected)
    (initialValueExpressions schema selected) env

def initialBindingCost (B : Nat) (key values : List Expression) : Nat :=
  B + inputSourceCost B key + inputSourceCost B values

def InitialBoundResult (program : policy_invariant.InvariantProgram) (schema : policy_map.MapSchema)
    (predicate : Expression) (key values : List Expression) (B : Nat) : opt.Opt Expression → Prop
  | .None => True
  | .Some output =>
      Represents output (fun env => expressionValue predicate
        (boundInitialEnvironment program.dimension schema key values env)) ∧
      expressionCost B output ≤ expressionCost (initialBindingCost B key values) predicate

theorem bind_initial_predicate_spec (program : policy_invariant.InvariantProgram) (schema : policy_map.MapSchema)
    (predicate : Expression) (key values : alloc.vec.Vec Expression) (B : Nat)
    (template : TemplateEstablished program schema predicate)
    (hpredicate : ScalarExprWF predicate) (hkey : InputsWF key.val) (hvalues : InputsWF values.val)
    (hkshape : key.val.length = schema.key.val.length) (hvshape : values.val.length = schema.values.val.length)
    (hdimension : program.dimension.val < Usize.max)
    (hcapacity : (templateCoordinates program schema).length < Usize.max) :
    (do
      let identity ← policy_map.identity program.dimension
      let binding ← policy_map.bind_map_cell schema (alloc.vec.Vec.deref key) (alloc.vec.Vec.deref values) identity
      match binding with
      | .None => ok (opt.Opt.None : opt.Opt Expression)
      | .Some substitution => policy_operator.substitute_expression predicate (alloc.vec.Vec.deref substitution))
        ⦃ InitialBoundResult program schema predicate key.val values.val B ⦄ := by
  have hlength : program.state.val.length + schema.key.val.length + schema.values.val.length < Usize.max := by
    simpa only [templateCoordinates, List.length_append] using hcapacity
  obtain ⟨coordinates, hcoordinates⟩ := template.1
  apply WP.spec_bind (identity_spec program.dimension hdimension)
  intro identity hidentity
  have hkeyValid : ∀ coordinate ∈ schema.key.val, coordinate.val < identity.val.length := by
    intro coordinate hmem
    rw [hidentity.1]
    exact coordinates_member_bound _ _ _ _ _ hcoordinates coordinate (by
      simp [mapLayout, alloc.vec.Vec.deref, Slice.from_val, lookupCoordinates,
        Std.Array.to_slice, Std.Array.empty, hmem])
  have hvalueValid : ∀ coordinate ∈ schema.values.val, coordinate.val < identity.val.length := by
    intro coordinate hmem
    rw [hidentity.1]
    exact coordinates_member_bound _ _ _ _ _ hcoordinates coordinate (by
      simp [mapLayout, alloc.vec.Vec.deref, Slice.from_val, lookupCoordinates,
        Std.Array.to_slice, Std.Array.empty, hmem])
  apply WP.spec_bind (bind_map_cell_spec schema (alloc.vec.Vec.deref key)
    (alloc.vec.Vec.deref values) identity
    (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hkshape.symm)
    (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hvshape.symm)
    hkeyValid hvalueValid
    (by simp only [alloc.vec.Vec.deref, Slice.from_val, hkshape]; omega)
    (by simp only [alloc.vec.Vec.deref, Slice.from_val, hvshape]; omega))
  intro result hresult
  cases result with
  | None => exact False.elim hresult
  | Some substitution =>
    have binding : CellBindingResult schema key.val values.val identity.val substitution := by
      simpa only [alloc.vec.Vec.deref, Slice.from_val] using hresult
    have hout := cell_binding_wf schema key.val values.val identity.val substitution binding hidentity.2.1 hkey hvalues
    have hcost : ∀ expression ∈ substitution.val,
        expressionCost B expression ≤ initialBindingCost B key.val values.val + 1 := by
      apply cell_binding_cost schema _ _ _ substitution binding B (initialBindingCost B key.val values.val + 1)
      · intro expression member
        rw [hidentity.2.2.2 B expression member]
        unfold initialBindingCost
        omega
      · intro expression member
        have := input_cost_le B key.val expression member
        unfold initialBindingCost
        omega
      · intro expression member
        have := input_cost_le B values.val expression member
        unfold initialBindingCost
        omega
    have environment (env : Std.Usize → ℚ) : inputEnv substitution.val hout env =
        boundInitialEnvironment program.dimension schema key.val values.val env := by
      rw [cell_binding_environment schema key.val values.val identity.val substitution binding
        hkshape.symm hvshape.symm hkeyValid hvalueValid hout env,
        identity_environment program.dimension identity hidentity env]
      rw [override_environment_values schema.values.val values.val env _
        (fun component => expressionValue (expressionAt values.val component) env) values.val.length
        (by intros; rfl),
        override_environment_values schema.key.val key.val env _
        (fun component => expressionValue (expressionAt key.val component) env) key.val.length
        (by intros; rfl)]
      simp only [boundInitialEnvironment, cellEnvironment, hkshape, hvshape]
    apply spec_mono (substitute_expression_spec predicate (alloc.vec.Vec.deref substitution) hpredicate
      (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hout)
      B (initialBindingCost B key.val values.val)
      (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hcost))
    intro output houtput
    cases output with
    | None => trivial
    | Some expression =>
      refine ⟨represents_congr _ _ _ houtput.1 ?_, houtput.2⟩
      intro env
      rw [deref_input_environment substitution _ hout env, environment env]

def InitialPredicateResult (program : policy_invariant.InvariantProgram) (schema : policy_map.MapSchema)
    (selected : opt.Opt Std.Usize) (predicate : Expression) (B : Nat) : opt.Opt Expression → Prop
  | .None => True
  | .Some output =>
      TemplateEstablished program schema predicate ∧ InitialSelectionValid schema selected ∧
      Represents output (fun env => expressionValue predicate (initialEnvironment program.dimension schema selected env)) ∧
      expressionCost B output ≤ expressionCost
        (initialBindingCost B (initialKeyExpressions schema selected) (initialValueExpressions schema selected)) predicate

/-- Retained cell amounts are evaluated in the original environment. The default branch
keeps the native key arbitrary; it substitutes only the declared absent-key amounts. -/
theorem map_initial_predicate_spec (program : policy_invariant.InvariantProgram) (schema : policy_map.MapSchema)
    (selected : opt.Opt Std.Usize) (predicate : Expression) (B : Nat)
    (valid : InitialValid schema) (source : InitialSourceWF schema) (hpredicate : ScalarExprWF predicate)
    (hdimension : program.dimension.val < Usize.max)
    (hcapacity : (templateCoordinates program schema).length < Usize.max) :
    policy_map.map_initial_predicate program schema selected predicate
      ⦃ InitialPredicateResult program schema selected predicate B ⦄ := by
  have hlength : program.state.val.length + schema.key.val.length + schema.values.val.length < Usize.max := by
    simpa only [templateCoordinates, List.length_append] using hcapacity
  unfold policy_map.map_initial_predicate
  apply WP.spec_bind (map_template_valid_spec program schema predicate hcapacity)
  intro admissible hadmissible
  cases admissible with
  | false => simp [InitialPredicateResult]
  | true =>
    simp only [↓reduceIte]
    have template := hadmissible rfl
    apply WP.spec_bind (initial_key_inputs_spec schema (by omega))
    rintro ⟨keyCoordinates, valueCoordinates, initial, defaults, key⟩ ⟨rfl, rfl, rfl, rfl, hkey⟩
    dsimp only at hkey ⊢
    have finish (selection : InitialSelectionValid schema selected) (key values : alloc.vec.Vec Expression)
        (hk : key.val = initialKeyExpressions schema selected)
        (hv : values.val = initialValueExpressions schema selected) :=
      bind_initial_predicate_spec program schema predicate key values B template hpredicate
        (by simpa only [hk] using (initial_selection_wf schema selected source selection).1)
        (by simpa only [hv] using (initial_selection_wf schema selected source selection).2)
        (by simpa only [hk] using (initial_selection_shape schema selected valid selection).1)
        (by simpa only [hv] using (initial_selection_shape schema selected valid selection).2)
        hdimension hcapacity
    cases selected with
    | None =>
      apply WP.spec_bind (constants_spec (alloc.vec.Vec.deref schema.default_values) (by
        simp only [alloc.vec.Vec.deref, Slice.from_val, valid.2.2.1]; omega))
      intro values hvalues
      apply spec_mono (finish trivial key values hkey (by
        simpa only [alloc.vec.Vec.deref, Slice.from_val, initialValueExpressions] using hvalues))
      intro result hresult
      cases result with
      | None => trivial
      | Some output =>
        refine ⟨template, trivial, ?_⟩
        simpa only [InitialBoundResult, hkey, hvalues, alloc.vec.Vec.deref, Slice.from_val,
          initialEnvironment, initialKeyExpressions, initialValueExpressions] using hresult
    | Some index =>
      change (if index >= alloc.vec.Vec.len schema.initial then ok opt.Opt.None else do
        let cell ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice policy_map.MapCell) schema.initial index
        let selectedKey ← policy_map.constants (alloc.vec.Vec.deref cell.key)
        let values ← alloc.vec.CloneVec.clone (amount.ScalarExpr.Insts.CoreCloneClone core.clone.CloneUsize) cell.values
        let identity ← policy_map.identity program.dimension
        let binding ← policy_map.bind_map_cell schema (alloc.vec.Vec.deref selectedKey) (alloc.vec.Vec.deref values) identity
        match binding with
        | .None => ok opt.Opt.None
        | .Some substitution => policy_operator.substitute_expression predicate (alloc.vec.Vec.deref substitution))
          ⦃ InitialPredicateResult program schema (opt.Opt.Some index) predicate B ⦄
      by_cases selectedValid : index.val < schema.initial.val.length
      · have hgood : ¬index >= alloc.vec.Vec.len schema.initial := by
          simpa [alloc.vec.Vec.len] using not_le.mpr selectedValid
        rw [ite_eq_right hgood]
        simp only [alloc.vec.Vec.index_slice_index]
        rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec schema.initial index selectedValid), ok_bind]
        have shape := valid.2.2.2 index.val selectedValid
        have keyshape : (schema.initial.val[index.val]'selectedValid).key.val.length = schema.key.val.length := by
          simpa only [initialCellAt, List.getD_eq_getElem _ _ selectedValid] using shape.1
        apply WP.spec_bind (constants_spec
          (alloc.vec.Vec.deref (schema.initial.val[index.val]'selectedValid).key) (by
            simp only [alloc.vec.Vec.deref, Slice.from_val, keyshape]; omega))
        intro selectedKey hselectedKey
        rw [vector_clone_eq _ _ (fun expression _ => expression_clone_eq expression), ok_bind]
        apply spec_mono (finish selectedValid selectedKey (schema.initial.val[index.val]'selectedValid).values
          (by simpa only [alloc.vec.Vec.deref, Slice.from_val, initialKeyExpressions, initialCellAt,
            List.getD_eq_getElem _ _ selectedValid] using hselectedKey)
          (by simp only [initialValueExpressions, initialCellAt, List.getD_eq_getElem _ _ selectedValid]))
        intro result hresult
        cases result with
        | None => trivial
        | Some output =>
          refine ⟨template, selectedValid, ?_⟩
          simpa only [InitialBoundResult, hselectedKey, alloc.vec.Vec.deref, Slice.from_val,
            initialEnvironment, initialKeyExpressions, initialValueExpressions, initialCellAt,
            List.getD_eq_getElem _ _ selectedValid] using hresult
      · have hbad : index >= alloc.vec.Vec.len schema.initial := by
          simpa [alloc.vec.Vec.len] using Nat.le_of_not_gt selectedValid
        simp only [ite_eq_left hbad, spec_ok, InitialPredicateResult]

end SemArb.Realization.PolicyMapInitial
