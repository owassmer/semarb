import SemArb.Realization.PolicyInvariantBase
import SemArb.Realization.PolicyExpression
import SemArb.Realization.PolicyEvent

/-! The native map template, global coordinates and simultaneous lookup slots are distinct
parts of one source environment. These guards inspect the actual source grammar. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace SemArb.Realization.PolicyMapCoordinates

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.PolicyOperator
open SemArb.Realization.PolicyInvariant SemArb.Realization.PolicyExpression
open SemArb.Realization.PolicyEvent

theorem contains_spec (indices : Slice Std.Usize) (coordinate : Std.Usize)
    (hlen : indices.val.length < Usize.max) :
    policy_map.contains indices coordinate ⦃ found => found = true ↔ coordinate ∈ indices.val ⦄ := by
  unfold policy_map.contains policy_map.contains_loop
  apply loop.spec_decr_nat
    (measure := fun s : Std.Usize × Bool => indices.val.length - s.1.val)
    (inv := fun s : Std.Usize × Bool => s.1.val ≤ indices.val.length ∧
      (s.2 = true ↔ coordinate ∈ indices.val.take s.1.val))
  · rintro ⟨index, found⟩ ⟨hile, hfound⟩
    dsimp only at *
    unfold policy_map.contains_loop.body
    by_cases hlt : index < Slice.len indices
    · rw [ite_eq_left hlt]
      have hi : index.val < indices.val.length := by simpa [Slice.len] using hlt
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec indices index (by simpa [Slice.length] using hi)), ok_bind]
      apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
      intro next hnext
      have hnextv : next.val = index.val + 1 := by simpa using hnext
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [hnextv, List.take_succ_eq_append_getElem hi]
      simp only [Bool.or_eq_true, decide_eq_true_eq, hfound, List.mem_append,
        List.mem_singleton]
      exact or_congr Iff.rfl eq_comm
    · rw [ite_eq_right hlt, spec_ok]
      have hend : index.val = indices.val.length := by
        have : ¬index.val < indices.val.length := by simpa [Slice.len] using hlt
        omega
      simpa only [hend, List.take_length] using hfound
  · simp

theorem append_indices_spec (indices : alloc.vec.Vec Std.Usize) (added : Slice Std.Usize)
    (hcapacity : indices.val.length + added.val.length < Usize.max) :
    policy_map.append_indices indices added ⦃ output => output.val = indices.val ++ added.val ⦄ := by
  unfold policy_map.append_indices policy_map.append_indices_loop
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec Std.Usize × Std.Usize => added.val.length - s.2.val)
    (inv := fun s : alloc.vec.Vec Std.Usize × Std.Usize =>
      s.2.val ≤ added.val.length ∧ s.1.val = indices.val ++ added.val.take s.2.val)
  · rintro ⟨current, index⟩ ⟨hile, hcurrent⟩
    dsimp only at *
    unfold policy_map.append_indices_loop.body
    by_cases hlt : index < Slice.len added
    · rw [ite_eq_left hlt]
      have hi : index.val < added.val.length := by simpa [Slice.len] using hlt
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec added index (by simpa [Slice.length] using hi)), ok_bind]
      apply WP.spec_bind (alloc.vec.Vec.push_spec current (added.val[index.val]'hi)
        (by rw [hcurrent]; simp only [List.length_append, List.length_take]; omega))
      intro next hnext
      apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
      intro index1 hindex1
      have hindex1v : index1.val = index.val + 1 := by simpa using hindex1
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [hnext, hcurrent, hindex1v, List.take_succ_eq_append_getElem hi, List.append_assoc]
    · rw [ite_eq_right hlt, spec_ok]
      have hend : index.val = added.val.length := by
        have : ¬index.val < added.val.length := by simpa [Slice.len] using hlt
        omega
      simpa only [hend, List.take_length] using hcurrent
  · simp

def IndependentPrefix (expression : Expression) (coordinates : Slice Std.Usize) (count : Nat) : Prop :=
  ∀ index, index < count → CoordinateFree (coordinates.val.getD index 0#usize) expression

theorem independent_prefix_succ (expression : Expression) (coordinates : Slice Std.Usize)
    (count : Nat) :
    IndependentPrefix expression coordinates (count + 1) ↔
      IndependentPrefix expression coordinates count ∧
      CoordinateFree (coordinates.val.getD count 0#usize) expression := by
  constructor
  · intro h
    exact ⟨fun j hj => h j (by omega), h count (by omega)⟩
  · rintro ⟨hbefore, hlast⟩ j hj
    by_cases heq : j = count
    · simpa only [heq] using hlast
    · exact hbefore j (by omega)

theorem independent_prefix_all (expression : Expression) (coordinates : Slice Std.Usize) :
    IndependentPrefix expression coordinates coordinates.val.length ↔
      ∀ coordinate ∈ coordinates.val, CoordinateFree coordinate expression := by
  constructor
  · intro h coordinate hmem
    obtain ⟨index, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
    simpa only [List.getD_eq_getElem _ _ hi] using h index hi
  · intro h index hi
    simpa only [List.getD_eq_getElem _ _ hi] using h _ (List.getElem_mem hi)

theorem independent_spec (expression : Expression) (coordinates : Slice Std.Usize)
    (hlen : coordinates.val.length < Usize.max) :
    policy_map.independent expression coordinates ⦃ valid => valid = true ↔
      ∀ coordinate ∈ coordinates.val, CoordinateFree coordinate expression ⦄ := by
  have hloop : policy_map.independent_loop expression coordinates 0#usize true
      ⦃ valid => valid = true ↔ IndependentPrefix expression coordinates coordinates.val.length ⦄ := by
    unfold policy_map.independent_loop
    apply loop.spec_decr_nat
      (measure := fun s : Std.Usize × Bool => coordinates.val.length - s.1.val)
      (inv := fun s : Std.Usize × Bool => s.1.val ≤ coordinates.val.length ∧
        (s.2 = true ↔ IndependentPrefix expression coordinates s.1.val))
    · rintro ⟨index, valid⟩ ⟨hile, hvalid⟩
      dsimp only at *
      unfold policy_map.independent_loop.body
      by_cases hlt : index < Slice.len coordinates
      · rw [ite_eq_left hlt]
        have hi : index.val < coordinates.val.length := by simpa [Slice.len] using hlt
        cases valid with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
          constructor
          · exact False.elim
          · intro hall
            have impossible := hvalid.mpr (fun j hj => hall j (by omega))
            cases impossible
        | true =>
          simp only [↓reduceIte]
          rw [eq_ok_of_spec_eq (Slice.index_usize_spec coordinates index
            (by simpa [Slice.length] using hi)), ok_bind]
          apply WP.spec_bind (expression_is_constant_spec expression (coordinates.val[index.val]'hi))
          intro nextValid hnextValid
          apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
          intro next hnext
          have hnextv : next.val = index.val + 1 := by simpa using hnext
          rw [spec_ok]
          dsimp only
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          rw [hnextv, independent_prefix_succ]
          have hbefore := hvalid.mp rfl
          simpa only [List.getD_eq_getElem _ _ hi, hbefore, true_and] using hnextValid
      · rw [ite_eq_right hlt, spec_ok]
        have hend : index.val = coordinates.val.length := by
          have : ¬index.val < coordinates.val.length := by simpa [Slice.len] using hlt
          omega
        simpa only [hend] using hvalid
    · simp [IndependentPrefix]
  simpa only [policy_map.independent, independent_prefix_all] using hloop

def lookupCoordinates (accesses : List policy_map.MapAccess) : List Std.Usize :=
  accesses.flatMap fun access => access.values.val

def mapLayout (globals : List Std.Usize) (schema : policy_map.MapSchema)
    (accesses : List policy_map.MapAccess) : List Std.Usize :=
  globals ++ schema.key.val ++ schema.values.val ++ lookupCoordinates accesses

def SourcePrefix {A : Type} (property : A → Prop) (values : List A) (count : Nat) : Prop :=
  ∀ (index : Nat) (hi : index < values.length), index < count → property (values[index]'hi)

theorem source_prefix_succ {A : Type} (property : A → Prop) (values : List A)
    (count : Nat) (hc : count < values.length) :
    SourcePrefix property values (count + 1) ↔
      SourcePrefix property values count ∧ property (values[count]'hc) := by
  constructor
  · intro h
    exact ⟨fun i hi hn => h i hi (by omega), h count hc (by omega)⟩
  · rintro ⟨hbefore, hcurrent⟩ i hi hn
    by_cases heq : i = count
    · subst i
      exact hcurrent
    · exact hbefore i hi (by omega)

theorem source_prefix_all {A : Type} (property : A → Prop) (values : List A) :
    SourcePrefix property values values.length ↔ ∀ value ∈ values, property value := by
  constructor
  · intro h value hmem
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
    exact h i hi hi
  · intro h i hi _
    exact h _ (List.getElem_mem hi)

theorem lookup_prefix_succ (accesses : List policy_map.MapAccess) (count : Nat)
    (hc : count < accesses.length) :
    lookupCoordinates (accesses.take (count + 1)) =
      lookupCoordinates (accesses.take count) ++ (accesses[count]'hc).values.val := by
  simp only [List.take_succ_eq_append_getElem hc, lookupCoordinates,
    List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem lookup_prefix_length (accesses : List policy_map.MapAccess) (count : Nat) :
    (lookupCoordinates (accesses.take count)).length ≤ (lookupCoordinates accesses).length := by
  have heq : lookupCoordinates accesses =
      lookupCoordinates (accesses.take count) ++ lookupCoordinates (accesses.drop count) := by
    simp only [lookupCoordinates, ← List.flatMap_append, List.take_append_drop]
  rw [heq, List.length_append]
  omega

def AccessShape (key values : alloc.vec.Vec Std.Usize) (access : policy_map.MapAccess) : Prop :=
  access.key.val.length = key.val.length ∧ access.values.val.length = values.val.length ∧
    access.increments.val.length = values.val.length

/-- Every lookup slot is retained in source order. A malformed shape cannot produce a
successful layout, even if its dynamic key later aliases another access. -/
theorem coordinate_layout_loop_spec (key values : alloc.vec.Vec Std.Usize)
    (accesses : Slice policy_map.MapAccess) (base : alloc.vec.Vec Std.Usize)
    (hlen : accesses.val.length < Usize.max)
    (hcapacity : base.val.length + (lookupCoordinates accesses.val).length < Usize.max) :
    policy_map.map_coordinates_loop0 key values accesses base 0#usize true
      ⦃ result => result.2 = true → result.1.val = base.val ++ lookupCoordinates accesses.val ∧
        ∀ access ∈ accesses.val, AccessShape key values access ⦄ := by
  unfold policy_map.map_coordinates_loop0
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec Std.Usize × Std.Usize × Bool => accesses.val.length - s.2.1.val)
    (inv := fun s : alloc.vec.Vec Std.Usize × Std.Usize × Bool => s.2.1.val ≤ accesses.val.length ∧
      s.1.val = base.val ++ lookupCoordinates (accesses.val.take s.2.1.val) ∧
      (s.2.2 = true → SourcePrefix (AccessShape key values) accesses.val s.2.1.val))
  · rintro ⟨coordinates, index, valid⟩ ⟨hile, hcoordinates, hshape⟩
    dsimp only at *
    unfold policy_map.map_coordinates_loop0.body
    by_cases hlt : index < Slice.len accesses
    · rw [ite_eq_left hlt]
      have hi : index.val < accesses.val.length := by simpa [Slice.len] using hlt
      cases valid with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        rw [eq_ok_of_spec_eq (Slice.index_usize_spec accesses index (by simpa [Slice.length] using hi)), ok_bind]
        apply WP.spec_bind (append_indices_spec coordinates
          (alloc.vec.Vec.deref (accesses.val[index.val]'hi).values) (by
            have hp := lookup_prefix_length accesses.val (index.val + 1)
            rw [lookup_prefix_succ accesses.val index.val hi, List.length_append] at hp
            simp only [hcoordinates, List.length_append, alloc.vec.Vec.deref, Slice.from_val]
            omega))
        intro next hnext
        apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
        intro index1 hindex1
        have hindex1v : index1.val = index.val + 1 := by simpa using hindex1
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
        · simp only [hnext, hcoordinates, alloc.vec.Vec.deref, Slice.from_val, hindex1v,
            lookup_prefix_succ accesses.val index.val hi, List.append_assoc]
        · intro hv
          rw [hindex1v, source_prefix_succ _ _ _ hi]
          refine ⟨hshape rfl, ?_⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hv
          exact ⟨by simpa [alloc.vec.Vec.len] using congrArg (fun n : Std.Usize => n.val) hv.1,
            by simpa [alloc.vec.Vec.len] using congrArg (fun n : Std.Usize => n.val) hv.2.1,
            by simpa [alloc.vec.Vec.len] using congrArg (fun n : Std.Usize => n.val) hv.2.2⟩
    · rw [ite_eq_right hlt, spec_ok]
      have hend : index.val = accesses.val.length := by
        have : ¬index.val < accesses.val.length := by simpa [Slice.len] using hlt
        omega
      intro hv
      refine ⟨by simpa only [hend, List.take_length] using hcoordinates, ?_⟩
      exact (source_prefix_all _ _).mp (by simpa only [hend] using hshape hv)
  · simp [lookupCoordinates, SourcePrefix]

theorem lookup_coordinates_loop_spec (accesses : Slice policy_map.MapAccess)
    (hlen : accesses.val.length < Usize.max)
    (hcapacity : (lookupCoordinates accesses.val).length < Usize.max) :
    policy_map.map_coordinates_loop1 accesses 0#usize (alloc.vec.Vec.new Std.Usize)
      ⦃ result => result.val = lookupCoordinates accesses.val ⦄ := by
  unfold policy_map.map_coordinates_loop1
  apply loop.spec_decr_nat
    (measure := fun s : Std.Usize × alloc.vec.Vec Std.Usize => accesses.val.length - s.1.val)
    (inv := fun s : Std.Usize × alloc.vec.Vec Std.Usize => s.1.val ≤ accesses.val.length ∧
      s.2.val = lookupCoordinates (accesses.val.take s.1.val))
  · rintro ⟨index, lookup⟩ ⟨hile, hlookup⟩
    dsimp only at *
    unfold policy_map.map_coordinates_loop1.body
    by_cases hlt : index < Slice.len accesses
    · rw [ite_eq_left hlt]
      have hi : index.val < accesses.val.length := by simpa [Slice.len] using hlt
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec accesses index (by simpa [Slice.length] using hi)), ok_bind]
      apply WP.spec_bind (append_indices_spec lookup
        (alloc.vec.Vec.deref (accesses.val[index.val]'hi).values) (by
          have hp := lookup_prefix_length accesses.val (index.val + 1)
          rw [lookup_prefix_succ accesses.val index.val hi, List.length_append] at hp
          simpa only [hlookup, alloc.vec.Vec.deref, Slice.from_val] using lt_of_le_of_lt hp hcapacity))
      intro next hnext
      apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
      intro index1 hindex1
      have hindex1v : index1.val = index.val + 1 := by simpa using hindex1
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      simp only [hnext, hlookup, hindex1v, lookup_prefix_succ accesses.val index.val hi,
        alloc.vec.Vec.deref, Slice.from_val]
    · rw [ite_eq_right hlt, spec_ok]
      have hend : index.val = accesses.val.length := by
        have : ¬index.val < accesses.val.length := by simpa [Slice.len] using hlt
        omega
      simpa only [hend, List.take_length] using hlookup
  · simp [lookupCoordinates]

def KeyExpression (dimension : Std.Usize) (templates lookup : List Std.Usize)
    (expression : Expression) : Prop :=
  ExpressionInDimension dimension expression ∧
    (∀ coordinate ∈ templates, CoordinateFree coordinate expression) ∧
    ∀ coordinate ∈ lookup, CoordinateFree coordinate expression

def IncrementExpression (dimension : Std.Usize) (templates : List Std.Usize)
    (expression : Expression) : Prop :=
  ExpressionInDimension dimension expression ∧
    ∀ coordinate ∈ templates, CoordinateFree coordinate expression

theorem key_expression_loop_spec (dimension : Std.Usize) (valid : Bool)
    (templates lookup : alloc.vec.Vec Std.Usize) (access : policy_map.MapAccess)
    (hkey : access.key.val.length < Usize.max)
    (htemplate : templates.val.length < Usize.max) (hlookup : lookup.val.length < Usize.max) :
    policy_map.map_coordinates_loop2_loop0 dimension valid templates lookup access 0#usize
      ⦃ result => result.2 = access.increments ∧ (result.1 = true → valid = true ∧
        ∀ expression ∈ access.key.val, KeyExpression dimension templates.val lookup.val expression) ⦄ := by
  unfold policy_map.map_coordinates_loop2_loop0
  apply loop.spec_decr_nat
    (measure := fun s : Bool × Std.Usize => access.key.val.length - s.2.val)
    (inv := fun s : Bool × Std.Usize => s.2.val ≤ access.key.val.length ∧
      (s.1 = true → valid = true ∧ SourcePrefix
        (KeyExpression dimension templates.val lookup.val) access.key.val s.2.val))
  · rintro ⟨current, part⟩ ⟨hile, hbefore⟩
    dsimp only at *
    unfold policy_map.map_coordinates_loop2_loop0.body
    by_cases hlt : part < alloc.vec.Vec.len access.key
    · rw [ite_eq_left hlt]
      have hi : part.val < access.key.val.length := by simpa [alloc.vec.Vec.len] using hlt
      cases current with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        rw [alloc.vec.Vec.index_slice_index,
          eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec access.key part hi), ok_bind]
        apply WP.spec_bind (expression_in_dimension_spec (access.key.val[part.val]'hi) dimension)
        intro inDimension hinDimension
        apply WP.spec_bind (independent_spec (access.key.val[part.val]'hi) (alloc.vec.Vec.deref templates)
          (by simpa [alloc.vec.Vec.deref] using htemplate))
        intro noTemplate hnoTemplate
        apply WP.spec_bind (independent_spec (access.key.val[part.val]'hi) (alloc.vec.Vec.deref lookup)
          (by simpa [alloc.vec.Vec.deref] using hlookup))
        intro noLookup hnoLookup
        apply WP.spec_bind (Usize.add_spec (x := part) (y := 1#usize) (by simp; omega))
        intro part1 hpart1
        have hpart1v : part1.val = part.val + 1 := by simpa using hpart1
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro hv
        have hbool : (inDimension = true ∧ noTemplate = true) ∧ noLookup = true := by
          simpa only [Bool.and_eq_true] using hv
        refine ⟨(hbefore rfl).1, ?_⟩
        rw [hpart1v, source_prefix_succ _ _ _ hi]
        refine ⟨(hbefore rfl).2, hinDimension.mp hbool.1.1, ?_, ?_⟩
        · simpa only [alloc.vec.Vec.deref, Slice.from_val] using hnoTemplate.mp hbool.1.2
        · simpa only [alloc.vec.Vec.deref, Slice.from_val] using hnoLookup.mp hbool.2
    · rw [ite_eq_right hlt, spec_ok]
      have hend : part.val = access.key.val.length := by
        have : ¬part.val < access.key.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      refine ⟨rfl, fun hv => ⟨(hbefore hv).1, ?_⟩⟩
      exact (source_prefix_all _ _).mp (by simpa only [hend] using (hbefore hv).2)
  · simp [SourcePrefix]

theorem increment_expression_loop_spec (dimension : Std.Usize) (valid : Bool)
    (templates : alloc.vec.Vec Std.Usize) (increments : alloc.vec.Vec Expression)
    (hlen : increments.val.length < Usize.max) (htemplate : templates.val.length < Usize.max) :
    policy_map.map_coordinates_loop2_loop1 dimension valid templates increments 0#usize
      ⦃ result => result = true → valid = true ∧
        ∀ expression ∈ increments.val, IncrementExpression dimension templates.val expression ⦄ := by
  unfold policy_map.map_coordinates_loop2_loop1
  apply loop.spec_decr_nat
    (measure := fun s : Bool × Std.Usize => increments.val.length - s.2.val)
    (inv := fun s : Bool × Std.Usize => s.2.val ≤ increments.val.length ∧
      (s.1 = true → valid = true ∧ SourcePrefix
        (IncrementExpression dimension templates.val) increments.val s.2.val))
  · rintro ⟨current, part⟩ ⟨hile, hbefore⟩
    dsimp only at *
    unfold policy_map.map_coordinates_loop2_loop1.body
    by_cases hlt : part < alloc.vec.Vec.len increments
    · rw [ite_eq_left hlt]
      have hi : part.val < increments.val.length := by simpa [alloc.vec.Vec.len] using hlt
      cases current with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        rw [alloc.vec.Vec.index_slice_index,
          eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec increments part hi), ok_bind]
        apply WP.spec_bind (expression_in_dimension_spec (increments.val[part.val]'hi) dimension)
        intro inDimension hinDimension
        apply WP.spec_bind (independent_spec (increments.val[part.val]'hi) (alloc.vec.Vec.deref templates)
          (by simpa [alloc.vec.Vec.deref] using htemplate))
        intro noTemplate hnoTemplate
        apply WP.spec_bind (Usize.add_spec (x := part) (y := 1#usize) (by simp; omega))
        intro part1 hpart1
        have hpart1v : part1.val = part.val + 1 := by simpa using hpart1
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro hv
        have hbool : inDimension = true ∧ noTemplate = true := by
          simpa only [Bool.and_eq_true] using hv
        refine ⟨(hbefore rfl).1, ?_⟩
        rw [hpart1v, source_prefix_succ _ _ _ hi]
        refine ⟨(hbefore rfl).2, hinDimension.mp hbool.1, ?_⟩
        simpa only [alloc.vec.Vec.deref, Slice.from_val] using hnoTemplate.mp hbool.2
    · rw [ite_eq_right hlt, spec_ok]
      have hend : part.val = increments.val.length := by
        have : ¬part.val < increments.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      intro hv
      refine ⟨(hbefore hv).1, ?_⟩
      exact (source_prefix_all _ _).mp (by simpa only [hend] using (hbefore hv).2)
  · simp [SourcePrefix]

def AccessExpressions (dimension : Std.Usize) (templates lookup : List Std.Usize)
    (access : policy_map.MapAccess) : Prop :=
  (∀ expression ∈ access.key.val, KeyExpression dimension templates lookup expression) ∧
    ∀ expression ∈ access.increments.val, IncrementExpression dimension templates expression

theorem access_expression_loop_spec (dimension : Std.Usize) (accesses : Slice policy_map.MapAccess)
    (templates lookup : alloc.vec.Vec Std.Usize) (hlen : accesses.val.length < Usize.max)
    (htemplate : templates.val.length < Usize.max) (hlookup : lookup.val.length < Usize.max)
    (hsource : ∀ access ∈ accesses.val, access.key.val.length < Usize.max ∧
      access.increments.val.length < Usize.max) :
    policy_map.map_coordinates_loop2 dimension accesses 0#usize true templates lookup
      ⦃ result => result = true →
        ∀ access ∈ accesses.val, AccessExpressions dimension templates.val lookup.val access ⦄ := by
  unfold policy_map.map_coordinates_loop2
  apply loop.spec_decr_nat
    (measure := fun s : Std.Usize × Bool => accesses.val.length - s.1.val)
    (inv := fun s : Std.Usize × Bool => s.1.val ≤ accesses.val.length ∧
      (s.2 = true → SourcePrefix (AccessExpressions dimension templates.val lookup.val)
        accesses.val s.1.val))
  · rintro ⟨index, valid⟩ ⟨hile, hbefore⟩
    dsimp only at *
    unfold policy_map.map_coordinates_loop2.body
    by_cases hlt : index < Slice.len accesses
    · rw [ite_eq_left hlt]
      have hi : index.val < accesses.val.length := by simpa [Slice.len] using hlt
      cases valid with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        rw [eq_ok_of_spec_eq (Slice.index_usize_spec accesses index (by simpa [Slice.length] using hi)), ok_bind]
        apply WP.spec_bind (key_expression_loop_spec dimension true templates lookup
          (accesses.val[index.val]'hi) (hsource _ (List.getElem_mem hi)).1 htemplate hlookup)
        rintro ⟨keyValid, increments⟩ ⟨rfl, hkeys⟩
        apply WP.spec_bind (increment_expression_loop_spec dimension keyValid templates
          (accesses.val[index.val]'hi).increments (hsource _ (List.getElem_mem hi)).2 htemplate)
        intro allValid hincrements
        apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
        intro index1 hindex1
        have hindex1v : index1.val = index.val + 1 := by simpa using hindex1
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro hv
        rw [hindex1v, source_prefix_succ _ _ _ hi]
        exact ⟨hbefore rfl, (hkeys (hincrements hv).1).2, (hincrements hv).2⟩
    · rw [ite_eq_right hlt, spec_ok]
      have hend : index.val = accesses.val.length := by
        have : ¬index.val < accesses.val.length := by simpa [Slice.len] using hlt
        omega
      intro hv
      exact (source_prefix_all _ _).mp (by simpa only [hend] using hbefore hv)
  · simp [SourcePrefix]

structure CoordinatesEstablished (dimension : Std.Usize) (globals : Slice Std.Usize)
    (schema : policy_map.MapSchema) (accesses : Slice policy_map.MapAccess)
    (coordinates : alloc.vec.Vec Std.Usize) : Prop where
  layout : coordinates.val = mapLayout globals.val schema accesses.val
  state_valid : StatePrefix dimension (alloc.vec.Vec.deref coordinates) coordinates.val.length
  key_nonempty : schema.key.val ≠ []
  values_nonempty : schema.values.val ≠ []
  default_shape : schema.default_values.val.length = schema.values.val.length
  access_shapes : ∀ access ∈ accesses.val, AccessShape schema.key schema.values access
  expressions : ∀ access ∈ accesses.val, AccessExpressions dimension
    (schema.key.val ++ schema.values.val) (lookupCoordinates accesses.val) access

def MapCoordinatesResult (dimension : Std.Usize) (globals : Slice Std.Usize)
    (schema : policy_map.MapSchema) (accesses : Slice policy_map.MapAccess) :
    opt.Opt (alloc.vec.Vec Std.Usize) → Prop
  | .None => True
  | .Some coordinates => CoordinatesEstablished dimension globals schema accesses coordinates

/-- The executable layout guard separates original global state, arbitrary-cell templates,
and all simultaneous lookups. Only source vector storage is bounded. -/
theorem map_coordinates_spec (dimension : Std.Usize) (globals : Slice Std.Usize)
    (schema : policy_map.MapSchema) (accesses : Slice policy_map.MapAccess)
    (hlen : accesses.val.length < Usize.max)
    (hcapacity : (mapLayout globals.val schema accesses.val).length < Usize.max) :
    policy_map.map_coordinates dimension globals schema accesses
      ⦃ MapCoordinatesResult dimension globals schema accesses ⦄ := by
  have hlength : globals.val.length + schema.key.val.length + schema.values.val.length +
      (lookupCoordinates accesses.val).length < Usize.max := by
    simpa only [mapLayout, List.length_append] using hcapacity
  unfold policy_map.map_coordinates
  simp only [alloc.vec.Vec.is_empty, ok_bind]
  by_cases hkey : schema.key.val = []
  · simp [hkey, MapCoordinatesResult]
  · have hkeylen : schema.key.val.length ≠ 0 := by
      intro hz
      cases hs : schema.key.val with
      | nil => exact hkey hs
      | cons head tail => simp [hs] at hz
    simp only [hkeylen, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hvalues : schema.values.val = []
    · simp [hvalues, MapCoordinatesResult]
    · have hvaluelen : schema.values.val.length ≠ 0 := by
        intro hz
        cases hs : schema.values.val with
        | nil => exact hvalues hs
        | cons head tail => simp [hs] at hz
      simp only [hvaluelen, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hbad : alloc.vec.Vec.len schema.default_values != alloc.vec.Vec.len schema.values
      · simp [hbad, MapCoordinatesResult]
      · rw [ite_eq_right hbad]
        have hdefault : schema.default_values.val.length = schema.values.val.length := by
          simpa [alloc.vec.Vec.len] using hbad
        apply WP.spec_bind (append_indices_spec (alloc.vec.Vec.new Std.Usize) globals (by
          change 0 + globals.val.length < Usize.max
          omega))
        intro first hfirst
        have hfirst' : first.val = globals.val := by simpa using hfirst
        apply WP.spec_bind (append_indices_spec first (alloc.vec.Vec.deref schema.key) (by
          simp only [hfirst', alloc.vec.Vec.deref, Slice.from_val]
          omega))
        intro second hsecond
        have hsecond' : second.val = globals.val ++ schema.key.val := by
          simpa only [hfirst', alloc.vec.Vec.deref, Slice.from_val] using hsecond
        apply WP.spec_bind (append_indices_spec second (alloc.vec.Vec.deref schema.values) (by
          simp only [hsecond', List.length_append, alloc.vec.Vec.deref, Slice.from_val]
          omega))
        intro base hbase
        have hbase' : base.val = globals.val ++ schema.key.val ++ schema.values.val := by
          simpa only [hsecond', alloc.vec.Vec.deref, Slice.from_val] using hbase
        apply WP.spec_bind (coordinate_layout_loop_spec schema.key schema.values accesses base hlen (by
          simpa only [hbase', List.length_append] using hlength))
        rintro ⟨coordinates, valid⟩ hcoordinates
        cases valid with
        | false => simp [MapCoordinatesResult]
        | true =>
          have hlayout : coordinates.val = mapLayout globals.val schema accesses.val := by
            simpa only [hbase', mapLayout] using (hcoordinates rfl).1
          apply WP.spec_bind (state_indices_valid_spec dimension (alloc.vec.Vec.deref coordinates) (by
            simpa only [alloc.vec.Vec.deref, Slice.from_val, hlayout] using hcapacity))
          intro stateValid hstate
          cases stateValid with
          | false => simp [MapCoordinatesResult]
          | true =>
            simp only [↓reduceIte]
            rw [vector_clone_eq core.clone.CloneUsize schema.key (fun _ _ => rfl), ok_bind]
            apply WP.spec_bind (append_indices_spec schema.key (alloc.vec.Vec.deref schema.values) (by
              simp only [alloc.vec.Vec.deref, Slice.from_val]
              omega))
            intro templates htemplates
            have htemplates' : templates.val = schema.key.val ++ schema.values.val := by
              simpa only [alloc.vec.Vec.deref, Slice.from_val] using htemplates
            apply WP.spec_bind (lookup_coordinates_loop_spec accesses hlen (by omega))
            intro lookup hlookup
            apply WP.spec_bind (access_expression_loop_spec dimension accesses templates lookup hlen
              (by simp only [htemplates', List.length_append]; omega)
              (by rw [hlookup]; omega) (by
                intro access hmem
                have hs := (hcoordinates rfl).2 access hmem
                exact ⟨by rw [hs.1]; omega, by rw [hs.2.2]; omega⟩))
            intro allValid hexpressions
            cases allValid with
            | false => simp [MapCoordinatesResult]
            | true =>
              simp only [↓reduceIte, spec_ok, MapCoordinatesResult]
              refine ⟨hlayout, ?_, hkey, hvalues, hdefault, (hcoordinates rfl).2, ?_⟩
              · simpa only [alloc.vec.Vec.deref, Slice.from_val] using hstate.mp rfl
              · simpa only [htemplates', hlookup] using hexpressions rfl

end SemArb.Realization.PolicyMapCoordinates
