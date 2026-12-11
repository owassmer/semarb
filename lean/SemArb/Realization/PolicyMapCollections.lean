import SemArb.Realization.PolicyMapInitial
import Mathlib.Data.List.Flatten

/-! Source coordinate inventories preserve every declared template and native lookup in
their original order. Counts here bound storage only; they do not bound a financial state. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace SemArb.Realization.PolicyMapCollections

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers
open SemArb.Realization.PolicyOperator SemArb.Realization.PolicyInvariant
open SemArb.Realization.PolicyMapCoordinates SemArb.Realization.PolicyMapClaims
open SemArb.Realization.PolicyExpression

theorem program_append_indices_spec (target : alloc.vec.Vec Std.Usize) (added : Slice Std.Usize)
    (hcapacity : target.val.length + added.val.length < Usize.max) :
    policy_map_program.append_indices target added ⦃ output => output.val = target.val ++ added.val ⦄ := by
  simpa only [policy_map_program.append_indices, policy_map_program.append_indices_loop,
    policy_map_program.append_indices_loop.body, policy_map.append_indices, policy_map.append_indices_loop,
    policy_map.append_indices_loop.body] using append_indices_spec target added hcapacity

theorem program_contains_spec (coordinates : Slice Std.Usize) (coordinate : Std.Usize)
    (hcapacity : coordinates.val.length < Usize.max) :
    policy_map_program.contains_coordinate coordinates coordinate
      ⦃ result => result = true ↔ coordinate ∈ coordinates.val ⦄ := by
  simpa only [policy_map_program.contains_coordinate, policy_map_program.contains_coordinate_loop,
    policy_map_program.contains_coordinate_loop.body, policy_map.contains, policy_map.contains_loop,
    policy_map.contains_loop.body] using contains_spec coordinates coordinate hcapacity

theorem program_independent_spec (expression : Expression) (coordinates : Slice Std.Usize)
    (hcapacity : coordinates.val.length < Usize.max) :
    policy_map_program.independent expression coordinates
      ⦃ result => result = true ↔ ∀ coordinate ∈ coordinates.val, CoordinateFree coordinate expression ⦄ := by
  simpa only [policy_map_program.independent, policy_map_program.independent_loop,
    policy_map_program.independent_loop.body, policy_map.independent, policy_map.independent_loop,
    policy_map.independent_loop.body] using independent_spec expression coordinates hcapacity

theorem flat_map_prefix_bound {α β : Type} (values : List α) (f : α → List β)
    (index : Nat) (hi : index < values.length) :
    ((values.take index).flatMap f).length + (f (values[index]'hi)).length ≤ (values.flatMap f).length := by
  have prefixBound := ((List.take_sublist (index + 1) values).flatMap f).length_le
  simpa only [List.take_succ_eq_append_getElem hi, List.flatMap_append,
    List.flatMap_singleton, List.length_append] using prefixBound

def declarationCoordinates (declaration : policy_map_program.MapDeclaration) : List Std.Usize :=
  declaration.schema.key.val ++ declaration.schema.values.val

def programTemplateCoordinates (maps : policy_map_program.MapProgram) : List Std.Usize :=
  maps.maps.val.flatMap declarationCoordinates

theorem template_coordinates_spec (maps : policy_map_program.MapProgram)
    (hcount : maps.maps.val.length < Usize.max)
    (hcapacity : (programTemplateCoordinates maps).length < Usize.max) :
    policy_map_program.template_coordinates maps
      ⦃ output => output.val = programTemplateCoordinates maps ⦄ := by
  unfold policy_map_program.template_coordinates policy_map_program.template_coordinates_loop
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec Std.Usize × Std.Usize => maps.maps.val.length - s.2.val)
    (inv := fun s => s.2.val ≤ maps.maps.val.length ∧
      s.1.val = (maps.maps.val.take s.2.val).flatMap declarationCoordinates)
  · rintro ⟨current, index⟩ ⟨hile, hcurrent⟩
    dsimp only at *
    unfold policy_map_program.template_coordinates_loop.body
    by_cases hlt : index < alloc.vec.Vec.len maps.maps
    · rw [ite_eq_left hlt]
      have hi : index.val < maps.maps.val.length := by simpa [alloc.vec.Vec.len] using hlt
      simp only [alloc.vec.Vec.index_slice_index]
      rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec maps.maps index hi), ok_bind]
      have bound := flat_map_prefix_bound maps.maps.val declarationCoordinates index.val hi
      simp only [declarationCoordinates, List.length_append, ← hcurrent] at bound
      unfold programTemplateCoordinates at hcapacity
      apply WP.spec_bind (program_append_indices_spec current
        (alloc.vec.Vec.deref (maps.maps.val[index.val]'hi).schema.key) (by
          simp only [alloc.vec.Vec.deref, Slice.from_val]; omega))
      intro first hfirst
      apply WP.spec_bind (program_append_indices_spec first
        (alloc.vec.Vec.deref (maps.maps.val[index.val]'hi).schema.values) (by
          simp only [alloc.vec.Vec.deref, Slice.from_val, hfirst, List.length_append]; omega))
      intro next hnext
      apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
      intro index1 hindex1
      have hv : index1.val = index.val + 1 := by simpa using hindex1
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      simp only [hnext, hfirst, hcurrent, hv, alloc.vec.Vec.deref, Slice.from_val,
        List.take_succ_eq_append_getElem hi, List.flatMap_append, List.flatMap_singleton,
        declarationCoordinates, List.append_assoc]
    · rw [ite_eq_right hlt, spec_ok]
      have hend : index.val = maps.maps.val.length := by
        have : ¬index.val < maps.maps.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      simpa only [hend, List.take_length, programTemplateCoordinates] using hcurrent
  · simp

def accessCoordinates (accesses : alloc.vec.Vec policy_map.MapAccess) : List Std.Usize :=
  accesses.val.flatMap (fun access => access.values.val)

def eventLookupCoordinates (event : policy_map_program.MapEvent) : List Std.Usize :=
  event.accesses.val.flatMap accessCoordinates

theorem access_coordinates_spec (accesses : alloc.vec.Vec (alloc.vec.Vec policy_map.MapAccess))
    (map : Std.Usize) (hmap : map.val < accesses.val.length) (initial : alloc.vec.Vec Std.Usize)
    (hcount : (accesses.val[map.val]'hmap).val.length < Usize.max)
    (hcapacity : initial.val.length + (accessCoordinates (accesses.val[map.val]'hmap)).length < Usize.max) :
    policy_map_program.event_lookup_coordinates_loop0_loop0 accesses initial map 0#usize
      ⦃ output => output.val = initial.val ++ accessCoordinates (accesses.val[map.val]'hmap) ⦄ := by
  unfold policy_map_program.event_lookup_coordinates_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec Std.Usize × Std.Usize => (accesses.val[map.val]'hmap).val.length - s.2.val)
    (inv := fun s => s.2.val ≤ (accesses.val[map.val]'hmap).val.length ∧
      s.1.val = initial.val ++ ((accesses.val[map.val]'hmap).val.take s.2.val).flatMap (fun access => access.values.val))
  · rintro ⟨current, index⟩ ⟨hile, hcurrent⟩
    dsimp only at *
    unfold policy_map_program.event_lookup_coordinates_loop0_loop0.body
    simp only [alloc.vec.Vec.index_slice_index]
    rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec accesses map hmap), ok_bind]
    by_cases hlt : index < alloc.vec.Vec.len (accesses.val[map.val]'hmap)
    · rw [ite_eq_left hlt]
      have hi : index.val < (accesses.val[map.val]'hmap).val.length := by simpa [alloc.vec.Vec.len] using hlt
      rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec (accesses.val[map.val]'hmap) index hi), ok_bind]
      have bound := flat_map_prefix_bound (accesses.val[map.val]'hmap).val
        (fun access => access.values.val) index.val hi
      apply WP.spec_bind (program_append_indices_spec current
        (alloc.vec.Vec.deref ((accesses.val[map.val]'hmap).val[index.val]'hi).values) (by
          simp only [alloc.vec.Vec.deref, Slice.from_val, hcurrent, List.length_append]
          unfold accessCoordinates at hcapacity
          omega))
      intro next hnext
      apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
      intro index1 hindex1
      have hv : index1.val = index.val + 1 := by simpa using hindex1
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      simp only [hnext, hcurrent, hv, alloc.vec.Vec.deref, Slice.from_val,
        List.take_succ_eq_append_getElem hi, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
    · rw [ite_eq_right hlt, spec_ok]
      have hend : index.val = (accesses.val[map.val]'hmap).val.length := by
        have : ¬index.val < (accesses.val[map.val]'hmap).val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      simpa only [hend, List.take_length, accessCoordinates] using hcurrent
  · simp

theorem event_lookup_coordinates_spec (event : policy_map_program.MapEvent)
    (hcount : event.accesses.val.length < Usize.max)
    (haccesses : ∀ accesses ∈ event.accesses.val, accesses.val.length < Usize.max)
    (hcapacity : (eventLookupCoordinates event).length < Usize.max) :
    policy_map_program.event_lookup_coordinates event
      ⦃ output => output.val = eventLookupCoordinates event ⦄ := by
  unfold policy_map_program.event_lookup_coordinates policy_map_program.event_lookup_coordinates_loop0
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec Std.Usize × Std.Usize => event.accesses.val.length - s.2.val)
    (inv := fun s => s.2.val ≤ event.accesses.val.length ∧
      s.1.val = (event.accesses.val.take s.2.val).flatMap accessCoordinates)
  · rintro ⟨current, index⟩ ⟨hile, hcurrent⟩
    dsimp only at *
    unfold policy_map_program.event_lookup_coordinates_loop0.body
    by_cases hlt : index < alloc.vec.Vec.len event.accesses
    · rw [ite_eq_left hlt]
      have hi : index.val < event.accesses.val.length := by simpa [alloc.vec.Vec.len] using hlt
      have bound := flat_map_prefix_bound event.accesses.val accessCoordinates index.val hi
      apply WP.spec_bind (access_coordinates_spec event.accesses index hi current
        (haccesses _ (List.getElem_mem hi)) (by
          rw [hcurrent]
          unfold eventLookupCoordinates at hcapacity
          omega))
      intro next hnext
      apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
      intro index1 hindex1
      have hv : index1.val = index.val + 1 := by simpa using hindex1
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      simp only [hnext, hcurrent, hv, List.take_succ_eq_append_getElem hi,
        List.flatMap_append, List.flatMap_singleton]
    · rw [ite_eq_right hlt, spec_ok]
      have hend : index.val = event.accesses.val.length := by
        have : ¬index.val < event.accesses.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      simpa only [hend, List.take_length, eventLookupCoordinates] using hcurrent
  · simp

def originalForbiddenCoordinates (maps : policy_map_program.MapProgram) : List Std.Usize :=
  programTemplateCoordinates maps ++ maps.events.val.flatMap eventLookupCoordinates

theorem original_forbidden_coordinates_spec (maps : policy_map_program.MapProgram)
    (initial : alloc.vec.Vec Std.Usize) (hcount : maps.events.val.length < Usize.max)
    (hmapcount : ∀ event ∈ maps.events.val, event.accesses.val.length < Usize.max)
    (haccesscount : ∀ event ∈ maps.events.val, ∀ accesses ∈ event.accesses.val, accesses.val.length < Usize.max)
    (hcapacity : initial.val.length + (maps.events.val.flatMap eventLookupCoordinates).length < Usize.max) :
    policy_map_program.original_initial_values_valid_loop0 maps initial 0#usize
      ⦃ output => output.1 = maps.maps ∧ output.2.val = initial.val ++ maps.events.val.flatMap eventLookupCoordinates ⦄ := by
  unfold policy_map_program.original_initial_values_valid_loop0
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec Std.Usize × Std.Usize => maps.events.val.length - s.2.val)
    (inv := fun s => s.2.val ≤ maps.events.val.length ∧
      s.1.val = initial.val ++ (maps.events.val.take s.2.val).flatMap eventLookupCoordinates)
  · rintro ⟨current, index⟩ ⟨hile, hcurrent⟩
    dsimp only at *
    unfold policy_map_program.original_initial_values_valid_loop0.body
    by_cases hlt : index < alloc.vec.Vec.len maps.events
    · rw [ite_eq_left hlt]
      have hi : index.val < maps.events.val.length := by simpa [alloc.vec.Vec.len] using hlt
      simp only [alloc.vec.Vec.index_slice_index]
      rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec maps.events index hi), ok_bind]
      have bound := flat_map_prefix_bound maps.events.val eventLookupCoordinates index.val hi
      apply WP.spec_bind (event_lookup_coordinates_spec (maps.events.val[index.val]'hi)
        (hmapcount _ (List.getElem_mem hi)) (haccesscount _ (List.getElem_mem hi)) (by omega))
      intro lookups hlookups
      apply WP.spec_bind (program_append_indices_spec current (alloc.vec.Vec.deref lookups) (by
        simp only [alloc.vec.Vec.deref, Slice.from_val, hcurrent, hlookups, List.length_append]
        omega))
      intro next hnext
      apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
      intro index1 hindex1
      have hv : index1.val = index.val + 1 := by simpa using hindex1
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      simp only [hnext, hcurrent, hlookups, hv, alloc.vec.Vec.deref, Slice.from_val,
        List.take_succ_eq_append_getElem hi, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
    · rw [ite_eq_right hlt, spec_ok]
      have hend : index.val = maps.events.val.length := by
        have : ¬index.val < maps.events.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      exact ⟨rfl, by simpa only [hend, List.take_length] using hcurrent⟩
  · simp

end SemArb.Realization.PolicyMapCollections
