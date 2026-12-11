import SemArb.Realization.PolicyMapAccessScope
import SemArb.Realization.PolicyMapInitialSource

/-! Admission of one original joint map program. The executable guard earns the complete
source shape, disjoint coordinate inventories and the independence needed by native-map
induction. Only original syntax storage and rational well-formedness are supplied. -/

set_option autoImplicit false
set_option maxHeartbeats 9000000

namespace SemArb.Realization.PolicyMapAdmission

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.PolicyOperator
open SemArb.Realization.PolicyInvariant SemArb.Realization.PolicyInvariantProgram
open SemArb.Realization.PolicyEvent SemArb.Realization.PolicyMapInitial
open SemArb.Realization.PolicyMapCoordinates SemArb.Realization.PolicyMapCollections
open SemArb.Realization.PolicyMapDeclarations SemArb.Realization.PolicyMapInitialSource
open SemArb.Realization.PolicyMapIndependence SemArb.Realization.PolicyMapAccessScope

def CoordinatesValid (dimension : Std.Usize) (coordinates : List Std.Usize) : Prop :=
  ∀ index, index < coordinates.length → coordinates.getD index 0#usize < dimension ∧
    ∀ previous, previous < index → coordinates.getD index 0#usize ≠ coordinates.getD previous 0#usize

theorem coordinates_valid_bound (dimension : Std.Usize) (coordinates : List Std.Usize)
    (valid : CoordinatesValid dimension coordinates) (coordinate : Std.Usize) (member : coordinate ∈ coordinates) :
    coordinate.val < dimension.val := by
  obtain ⟨index, hi, rfl⟩ := List.mem_iff_getElem.mp member
  simpa only [List.getD_eq_getElem _ _ hi, UScalar.lt_equiv] using (valid index hi).1

theorem flat_map_member_length {α β : Type} (values : List α) (f : α → List β)
    (value : α) (member : value ∈ values) : (f value).length ≤ (values.flatMap f).length := by
  obtain ⟨index, hi, rfl⟩ := List.mem_iff_getElem.mp member
  have bound := flat_map_prefix_bound values f index hi
  omega

def MapAccessPrefix (dimension : Std.Usize) (globals : alloc.vec.Vec Std.Usize)
    (declarations : alloc.vec.Vec policy_map_program.MapDeclaration)
    (accesses : alloc.vec.Vec (alloc.vec.Vec policy_map.MapAccess)) (count : Nat) : Prop :=
  ∀ (map : Nat) (hm : map < declarations.val.length) (ha : map < accesses.val.length), map < count →
    ∃ coordinates, CoordinatesEstablished dimension (alloc.vec.Vec.deref globals)
      (declarations.val[map]'hm).schema (alloc.vec.Vec.deref (accesses.val[map]'ha)) coordinates

theorem map_access_prefix_succ (dimension : Std.Usize) (globals : alloc.vec.Vec Std.Usize)
    (declarations : alloc.vec.Vec policy_map_program.MapDeclaration)
    (accesses : alloc.vec.Vec (alloc.vec.Vec policy_map.MapAccess)) (count : Nat)
    (hm : count < declarations.val.length) (ha : count < accesses.val.length) :
    MapAccessPrefix dimension globals declarations accesses (count + 1) ↔
      MapAccessPrefix dimension globals declarations accesses count ∧
      ∃ coordinates, CoordinatesEstablished dimension (alloc.vec.Vec.deref globals)
        (declarations.val[count]'hm).schema (alloc.vec.Vec.deref (accesses.val[count]'ha)) coordinates := by
  constructor
  · intro before
    exact ⟨fun index hi hj hn => before index hi hj (by omega), before count hm ha (by omega)⟩
  · rintro ⟨before, current⟩ index hi hj hn
    by_cases equal : index = count
    · subst index
      exact current
    · exact before index hi hj (by omega)

theorem event_map_coordinates_spec (dimension : Std.Usize) (globals : alloc.vec.Vec Std.Usize)
    (declarations : alloc.vec.Vec policy_map_program.MapDeclaration)
    (accesses : alloc.vec.Vec (alloc.vec.Vec policy_map.MapAccess)) (initial : Bool)
    (shape : accesses.val.length = declarations.val.length)
    (hcount : declarations.val.length < Usize.max)
    (haccesses : ∀ values ∈ accesses.val, values.val.length < Usize.max)
    (hcapacity : ∀ declaration ∈ declarations.val, ∀ values ∈ accesses.val,
      (mapLayout globals.val declaration.schema values.val).length < Usize.max) :
    policy_map_program.map_program_valid_loop0_loop0 dimension globals declarations initial accesses 0#usize
      ⦃ result => result = true → initial = true ∧
        MapAccessPrefix dimension globals declarations accesses declarations.val.length ⦄ := by
  unfold policy_map_program.map_program_valid_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun s : Bool × Std.Usize => declarations.val.length - s.2.val)
    (inv := fun s => s.2.val ≤ declarations.val.length ∧ (s.1 = true → initial = true ∧
      MapAccessPrefix dimension globals declarations accesses s.2.val))
  · rintro ⟨valid, index⟩ ⟨hile, hbefore⟩
    dsimp only at *
    unfold policy_map_program.map_program_valid_loop0_loop0.body
    by_cases hlt : index < alloc.vec.Vec.len declarations
    · rw [ite_eq_left hlt]
      have hi : index.val < declarations.val.length := by simpa [alloc.vec.Vec.len] using hlt
      have ha : index.val < accesses.val.length := by rw [shape]; exact hi
      cases valid with
      | false => simp
      | true =>
        simp only [↓reduceIte, alloc.vec.Vec.index_slice_index]
        rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec declarations index hi), ok_bind,
          eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec accesses index ha), ok_bind]
        apply WP.spec_bind (map_coordinates_spec dimension (alloc.vec.Vec.deref globals)
          (declarations.val[index.val]'hi).schema (alloc.vec.Vec.deref (accesses.val[index.val]'ha))
          (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using haccesses _ (List.getElem_mem ha))
          (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using
            hcapacity _ (List.getElem_mem hi) _ (List.getElem_mem ha)))
        intro result hresult
        cases result with
        | None =>
          simp only [ok_bind]
          apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
          intro next hn
          have hv : next.val = index.val + 1 := by simpa using hn
          rw [spec_ok]
          dsimp only
          exact ⟨⟨by omega, by simp⟩, by omega⟩
        | Some coordinates =>
          simp only [ok_bind]
          apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
          intro next hn
          have hv : next.val = index.val + 1 := by simpa using hn
          rw [spec_ok]
          dsimp only
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          intro _
          refine ⟨(hbefore rfl).1, ?_⟩
          rw [hv, map_access_prefix_succ _ _ _ _ _ hi ha]
          exact ⟨(hbefore rfl).2, coordinates, hresult⟩
    · rw [ite_eq_right hlt, spec_ok]
      have hend : index.val = declarations.val.length := by
        have : ¬index.val < declarations.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      simpa only [hend] using hbefore
  · simp [MapAccessPrefix]

structure AdmissionStorage (program : policy_invariant.InvariantProgram) (maps : policy_map_program.MapProgram)
    (witness : policy_map_program.MapInvariantWitness) : Prop where
  declarations : DeclarationSourceStorage program maps witness
  dimension : program.dimension.val < Usize.max
  native_events : maps.events.val.length < Usize.max
  initial : program.initial.val.length < Usize.max
  premises : program.premises.val.length < Usize.max
  initial_values : ∀ declaration ∈ maps.maps.val, ∀ cell ∈ declaration.schema.initial.val, cell.values.val.length < Usize.max
  all_coordinates : program.state.val.length + (originalForbiddenCoordinates maps).length < Usize.max
  event_wf : ∀ event ∈ program.events.val, TransitionWF event.transition
  updated : ∀ event ∈ program.events.val, event.updated.val.length < Usize.max
  paths : ∀ event ∈ program.events.val, ∀ path ∈ event.transition.coordinates.val, path.postings.val.length < Usize.max
  event_support : ∀ event ∈ program.events.val, event.transition.constraints.val.length < Usize.max
  cash : ∀ event ∈ program.events.val, event.cash.val.length < Usize.max
  required : ∀ event ∈ program.events.val, ∀ account ∈ event.cash.val, account.required.val.length < Usize.max
  native_maps : ∀ event ∈ maps.events.val, event.accesses.val.length < Usize.max
  accesses : ∀ event ∈ maps.events.val, ∀ values ∈ event.accesses.val, values.val.length < Usize.max
  keys : ∀ event ∈ maps.events.val, ∀ values ∈ event.accesses.val, ∀ access ∈ values.val, access.key.val.length < Usize.max
  increments : ∀ event ∈ maps.events.val, ∀ values ∈ event.accesses.val, ∀ access ∈ values.val, access.increments.val.length < Usize.max
  layouts : ∀ declaration ∈ maps.maps.val, ∀ event ∈ maps.events.val, ∀ values ∈ event.accesses.val,
    (mapLayout program.state.val declaration.schema values.val).length < Usize.max

theorem all_coordinates_length (program : policy_invariant.InvariantProgram) (maps : policy_map_program.MapProgram)
    (witness : policy_map_program.MapInvariantWitness) (storage : AdmissionStorage program maps witness) :
    program.state.val.length + (programTemplateCoordinates maps).length +
      (maps.events.val.flatMap eventLookupCoordinates).length < Usize.max := by
  have := storage.all_coordinates
  simpa only [originalForbiddenCoordinates, List.length_append, Nat.add_assoc] using this

structure NativeEventEstablished (program : policy_invariant.InvariantProgram) (maps : policy_map_program.MapProgram)
    (event : policy_map_program.MapEvent) (source : policy_invariant.InvariantEvent) : Prop where
  shape : event.accesses.val.length = maps.maps.val.length
  coordinates : CoordinatesValid program.dimension
    (program.state.val ++ programTemplateCoordinates maps ++ eventLookupCoordinates event)
  original : ∃ wf : TransitionWF source.transition,
    EventIndependent program source (programTemplateCoordinates maps) wf
  lookups : AccessesIndependent event (programTemplateCoordinates maps) (eventLookupCoordinates event)
  maps_valid : MapAccessPrefix program.dimension program.state maps.maps event.accesses maps.maps.val.length

def EventPrefix (program : policy_invariant.InvariantProgram) (maps : policy_map_program.MapProgram)
    (count : Nat) : Prop :=
  ∀ (index : Nat) (hi : index < maps.events.val.length) (hp : index < program.events.val.length), index < count →
    NativeEventEstablished program maps (maps.events.val[index]'hi) (program.events.val[index]'hp)

theorem event_prefix_succ (program : policy_invariant.InvariantProgram) (maps : policy_map_program.MapProgram)
    (count : Nat) (hi : count < maps.events.val.length) (hp : count < program.events.val.length) :
    EventPrefix program maps (count + 1) ↔ EventPrefix program maps count ∧
      NativeEventEstablished program maps (maps.events.val[count]'hi) (program.events.val[count]'hp) := by
  constructor
  · intro before
    exact ⟨fun index hm hs hn => before index hm hs (by omega), before count hi hp (by omega)⟩
  · rintro ⟨before, current⟩ index hm hs hn
    by_cases same : index = count
    · subst index
      exact current
    · exact before index hm hs (by omega)

theorem map_program_events_spec (program : policy_invariant.InvariantProgram) (maps : policy_map_program.MapProgram)
    (witness : policy_map_program.MapInvariantWitness) (storage : AdmissionStorage program maps witness)
    (shape : maps.events.val.length = program.events.val.length)
    (templates coordinates : alloc.vec.Vec Std.Usize)
    (htemplates : templates.val = programTemplateCoordinates maps)
    (hcoordinates : coordinates.val = program.state.val ++ programTemplateCoordinates maps)
    (hglobals : ∀ coordinate ∈ program.state.val, coordinate.val < program.dimension.val) :
    policy_map_program.map_program_valid_loop0 program.dimension program.state program.initial program.bounds
      program.premises program.events program.wealth maps.maps maps.events templates coordinates 0#usize true
      ⦃ result => result = true → EventPrefix program maps maps.events.val.length ⦄ := by
  have total := all_coordinates_length program maps witness storage
  have templateCapacity : templates.val.length < Usize.max := by rw [htemplates]; omega
  have stateCapacity : program.state.val.length < Usize.max := by omega
  unfold policy_map_program.map_program_valid_loop0
  apply loop.spec_decr_nat
    (measure := fun s : Std.Usize × Bool => maps.events.val.length - s.1.val)
    (inv := fun s => s.1.val ≤ maps.events.val.length ∧ (s.2 = true → EventPrefix program maps s.1.val))
  · rintro ⟨index, valid⟩ ⟨hile, hbefore⟩
    dsimp only at *
    unfold policy_map_program.map_program_valid_loop0.body
    by_cases hlt : index < alloc.vec.Vec.len maps.events
    · rw [ite_eq_left hlt]
      have hi : index.val < maps.events.val.length := by simpa [alloc.vec.Vec.len] using hlt
      have hp : index.val < program.events.val.length := by rw [← shape]; exact hi
      have hm := List.getElem_mem hi
      have hs := List.getElem_mem hp
      cases valid with
      | false => simp
      | true =>
        simp only [↓reduceIte, alloc.vec.Vec.index_slice_index]
        rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec maps.events index hi), ok_bind]
        by_cases bad : alloc.vec.Vec.len (maps.events.val[index.val]'hi).accesses != alloc.vec.Vec.len maps.maps
        · rw [ite_eq_left bad]
          apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by have := storage.native_events; simp; omega))
          intro next hn
          have hv : next.val = index.val + 1 := by simpa using hn
          rw [spec_ok]
          dsimp only
          exact ⟨⟨by omega, by simp⟩, by omega⟩
        · rw [ite_eq_right bad]
          have eventShape : (maps.events.val[index.val]'hi).accesses.val.length = maps.maps.val.length := by
            simpa [alloc.vec.Vec.len] using bad
          have lookupBound := flat_map_member_length maps.events.val eventLookupCoordinates _ hm
          apply WP.spec_bind (event_lookup_coordinates_spec (maps.events.val[index.val]'hi)
            (storage.native_maps _ hm) (storage.accesses _ hm) (by omega))
          intro lookups hlookups
          rw [vector_clone_eq core.clone.CloneUsize coordinates (fun _ _ => rfl), ok_bind]
          apply WP.spec_bind (program_append_indices_spec coordinates (alloc.vec.Vec.deref lookups) (by
            simp only [hcoordinates, List.length_append, alloc.vec.Vec.deref, Slice.from_val, hlookups]
            omega))
          intro all hall
          have hall' : all.val = program.state.val ++ programTemplateCoordinates maps ++
              eventLookupCoordinates (maps.events.val[index.val]'hi) := by
            simpa only [hcoordinates, alloc.vec.Vec.deref, Slice.from_val, hlookups] using hall
          apply WP.spec_bind (state_indices_valid_spec program.dimension (alloc.vec.Vec.deref all) (by
            simp only [alloc.vec.Vec.deref, Slice.from_val, hall', List.length_append]; omega))
          intro coordinateValid hcoordinateValid
          apply WP.spec_bind (event_independent_spec program index hp (alloc.vec.Vec.deref templates)
            (storage.event_wf _ hs) storage.dimension stateCapacity hglobals (storage.updated _ hs)
            (storage.paths _ hs) (storage.event_support _ hs) (storage.cash _ hs) (storage.required _ hs)
            (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using templateCapacity))
          intro originalValid horiginal
          apply WP.spec_bind (accesses_independent_spec (maps.events.val[index.val]'hi)
            (alloc.vec.Vec.deref templates) (alloc.vec.Vec.deref lookups)
            (storage.native_maps _ hm) (storage.accesses _ hm) (storage.keys _ hm) (storage.increments _ hm)
            (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using templateCapacity)
            (by simp only [alloc.vec.Vec.deref, Slice.from_val, hlookups]; omega))
          intro lookupValid hlookup
          apply WP.spec_bind (event_map_coordinates_spec program.dimension program.state maps.maps
            (maps.events.val[index.val]'hi).accesses ((coordinateValid && originalValid) && lookupValid)
            eventShape storage.declarations.maps_count (storage.accesses _ hm)
            (fun declaration member => storage.layouts declaration member _ hm))
          intro nextValid hnextValid
          apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by have := storage.native_events; simp; omega))
          intro next hn
          have hv : next.val = index.val + 1 := by simpa using hn
          rw [spec_ok]
          dsimp only
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          intro accepted
          have flags : (coordinateValid = true ∧ originalValid = true) ∧ lookupValid = true := by
            simpa only [Bool.and_eq_true] using (hnextValid accepted).1
          rw [hv, event_prefix_succ _ _ _ hi hp]
          refine ⟨hbefore rfl, eventShape, ?_, ?_, ?_, (hnextValid accepted).2⟩
          · simpa only [StatePrefix, CoordinatesValid, alloc.vec.Vec.deref, Slice.from_val, hall']
              using hcoordinateValid.mp flags.1.1
          · refine ⟨storage.event_wf _ hs, ?_⟩
            simpa only [alloc.vec.Vec.deref, Slice.from_val, htemplates] using horiginal flags.1.2
          · simpa only [alloc.vec.Vec.deref, Slice.from_val, htemplates, hlookups] using hlookup flags.2
    · rw [ite_eq_right hlt, spec_ok]
      have hend : index.val = maps.events.val.length := by
        have : ¬index.val < maps.events.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      simpa only [hend] using hbefore
  · simp [EventPrefix]

structure MapProgramEstablished (program : policy_invariant.InvariantProgram) (maps : policy_map_program.MapProgram)
    (witness : policy_map_program.MapInvariantWitness) : Prop where
  predicates_shape : witness.predicates.val.length = maps.maps.val.length
  events_shape : maps.events.val.length = program.events.val.length
  bounds_shape : program.bounds.val.length = program.dimension.val
  coordinates : CoordinatesValid program.dimension (program.state.val ++ programTemplateCoordinates maps)
  source : SourceIndependent program (programTemplateCoordinates maps)
  declarations : DeclarationsEstablished program maps witness
  initial : ∀ declaration ∈ maps.maps.val,
    InitialValuesAllowed program.dimension declaration.schema (originalForbiddenCoordinates maps)
  events : EventPrefix program maps maps.events.val.length

theorem map_program_valid_spec (program : policy_invariant.InvariantProgram) (maps : policy_map_program.MapProgram)
    (witness : policy_map_program.MapInvariantWitness) (storage : AdmissionStorage program maps witness) :
    policy_map_program.map_program_valid program maps witness
      ⦃ result => result = true → MapProgramEstablished program maps witness ⦄ := by
  have total := all_coordinates_length program maps witness storage
  unfold policy_map_program.map_program_valid
  by_cases badPredicates : alloc.vec.Vec.len maps.maps != alloc.vec.Vec.len witness.predicates
  · simp [badPredicates]
  · rw [ite_eq_right badPredicates]
    have predicatesShape : witness.predicates.val.length = maps.maps.val.length := by
      symm
      simpa [alloc.vec.Vec.len] using badPredicates
    by_cases badEvents : alloc.vec.Vec.len maps.events != alloc.vec.Vec.len program.events
    · simp [badEvents]
    · rw [ite_eq_right badEvents]
      have eventsShape : maps.events.val.length = program.events.val.length := by
        simpa [alloc.vec.Vec.len] using badEvents
      by_cases badBounds : alloc.vec.Vec.len program.bounds != program.dimension
      · simp [badBounds]
      · rw [ite_eq_right badBounds]
        have boundsShape : program.bounds.val.length = program.dimension.val := by
          simpa [alloc.vec.Vec.len] using badBounds
        apply WP.spec_bind (template_coordinates_spec maps storage.declarations.maps_count (by omega))
        intro templates htemplates
        rw [vector_clone_eq core.clone.CloneUsize program.state (fun _ _ => rfl), ok_bind]
        apply WP.spec_bind (program_append_indices_spec program.state (alloc.vec.Vec.deref templates)
          (by simp only [alloc.vec.Vec.deref, Slice.from_val, htemplates]; omega))
        intro coordinates hcoordinates
        have hcoordinates' : coordinates.val = program.state.val ++ programTemplateCoordinates maps := by
          simpa only [alloc.vec.Vec.deref, Slice.from_val, htemplates] using hcoordinates
        apply WP.spec_bind (state_indices_valid_spec program.dimension (alloc.vec.Vec.deref coordinates)
          (by simp only [alloc.vec.Vec.deref, Slice.from_val, hcoordinates', List.length_append]; omega))
        intro coordinateValid hcoordinate
        cases coordinateValid with
        | false => simp
        | true =>
          simp only [↓reduceIte]
          have coordinatesValid : CoordinatesValid program.dimension (program.state.val ++ programTemplateCoordinates maps) := by
            simpa only [CoordinatesValid, StatePrefix, alloc.vec.Vec.deref, Slice.from_val, hcoordinates'] using hcoordinate.mp rfl
          apply WP.spec_bind (source_independent_spec program (alloc.vec.Vec.deref templates)
            storage.initial storage.premises (by simp only [alloc.vec.Vec.deref, Slice.from_val, htemplates]; omega))
          intro sourceValid hsource
          cases sourceValid with
          | false => simp
          | true =>
            simp only [↓reduceIte]
            apply WP.spec_bind (declarations_valid_spec program maps witness ⟨storage.declarations, predicatesShape⟩)
            intro declarationsValid hdeclarations
            cases declarationsValid with
            | false => simp
            | true =>
              simp only [↓reduceIte]
              apply WP.spec_bind (original_initial_values_valid_spec program maps storage.declarations.maps_count
                storage.native_events storage.native_maps storage.accesses storage.declarations.initial_count storage.initial_values
                (by have := storage.all_coordinates; omega))
              intro initialValid hinitial
              cases initialValid with
              | false => simp
              | true =>
                simp only [↓reduceIte]
                apply spec_mono (map_program_events_spec program maps witness storage eventsShape templates coordinates
                  htemplates hcoordinates' (by
                    intro coordinate member
                    exact coordinates_valid_bound _ _ coordinatesValid coordinate (List.mem_append_left _ member)))
                intro result hresult accepted
                exact ⟨predicatesShape, eventsShape, boundsShape, coordinatesValid,
                  by simpa only [alloc.vec.Vec.deref, Slice.from_val, htemplates] using hsource rfl,
                  hdeclarations rfl, hinitial rfl, hresult accepted⟩

theorem admitted_native_key_shape (program : policy_invariant.InvariantProgram) (maps : policy_map_program.MapProgram)
    (witness : policy_map_program.MapInvariantWitness) (admitted : MapProgramEstablished program maps witness)
    (map : Nat) (hm : map < maps.maps.val.length) (key : List ℚ)
    (member : key ∈ initialKeys (maps.maps.val[map]'hm).schema) :
    NativeKeyShape (maps.maps.val[map]'hm).schema key := by
  have hp : map < witness.predicates.val.length := by rw [admitted.predicates_shape]; exact hm
  have valid := (admitted.declarations.declarations map hm hp hm).1
  exact initial_keys_shape _ valid key member

end SemArb.Realization.PolicyMapAdmission
