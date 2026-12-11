import SemArb.Realization.PolicyMapCollections

/-! Initial source amounts may depend on the original world coordinates. They cannot
depend on any arbitrary map template or any future event's native lookup slots. This guard
traverses every original cell and expression rather than substituting a sampled state. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000

namespace SemArb.Realization.PolicyMapInitialSource

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.PolicyOperator
open SemArb.Realization.PolicyInvariant SemArb.Realization.PolicyInvariantProgram
open SemArb.Realization.PolicyExpression SemArb.Realization.PolicyEvent
open SemArb.Realization.PolicyMapCollections SemArb.Realization.PolicyMapCoordinates

def InitialValueAllowed (dimension : Std.Usize) (forbidden : List Std.Usize) (expression : Expression) : Prop :=
  ExpressionInDimension dimension expression ∧
    ∀ coordinate ∈ forbidden, CoordinateFree coordinate expression

theorem initial_cell_values_spec (dimension : Std.Usize) (cells : alloc.vec.Vec policy_map.MapCell)
    (forbidden : Slice Std.Usize) (cell : Std.Usize) (hcell : cell.val < cells.val.length)
    (initial : Bool) (hcount : (cells.val[cell.val]'hcell).values.val.length < Usize.max)
    (hforbidden : forbidden.val.length < Usize.max) :
    policy_map_program.initial_values_valid_loop0_loop0 dimension cells forbidden cell initial 0#usize
      ⦃ result => result = true → initial = true ∧
        ∀ expression ∈ (cells.val[cell.val]'hcell).values.val, InitialValueAllowed dimension forbidden.val expression ⦄ := by
  unfold policy_map_program.initial_values_valid_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun s : Bool × Std.Usize => (cells.val[cell.val]'hcell).values.val.length - s.2.val)
    (inv := fun s => s.2.val ≤ (cells.val[cell.val]'hcell).values.val.length ∧
      (s.1 = true → initial = true ∧ SourcePrefix (InitialValueAllowed dimension forbidden.val)
        (cells.val[cell.val]'hcell).values.val s.2.val))
  · rintro ⟨valid, index⟩ ⟨hile, hbefore⟩
    dsimp only at *
    unfold policy_map_program.initial_values_valid_loop0_loop0.body
    simp only [alloc.vec.Vec.index_slice_index]
    rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec cells cell hcell), ok_bind]
    by_cases hlt : index < alloc.vec.Vec.len (cells.val[cell.val]'hcell).values
    · rw [ite_eq_left hlt]
      have hi : index.val < (cells.val[cell.val]'hcell).values.val.length := by simpa [alloc.vec.Vec.len] using hlt
      cases valid with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec (cells.val[cell.val]'hcell).values index hi), ok_bind]
        apply WP.spec_bind (expression_in_dimension_spec ((cells.val[cell.val]'hcell).values.val[index.val]'hi) dimension)
        intro bounded hbounded
        simp only [ok_bind]
        apply WP.spec_bind (program_independent_spec ((cells.val[cell.val]'hcell).values.val[index.val]'hi) forbidden hforbidden)
        intro original horiginal
        apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
        intro next hn
        have hv : next.val = index.val + 1 := by simpa using hn
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro accepted
        have flags : bounded = true ∧ original = true := by
          simpa only [Bool.and_eq_true] using accepted
        refine ⟨(hbefore rfl).1, ?_⟩
        rw [hv, source_prefix_succ _ _ _ hi]
        exact ⟨(hbefore rfl).2, hbounded.mp flags.1, horiginal.mp flags.2⟩
    · rw [ite_eq_right hlt, spec_ok]
      have hend : index.val = (cells.val[cell.val]'hcell).values.val.length := by
        have : ¬index.val < (cells.val[cell.val]'hcell).values.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      intro accepted
      exact ⟨(hbefore accepted).1, (source_prefix_all _ _).mp (by simpa only [hend] using (hbefore accepted).2)⟩
  · simp [SourcePrefix]

def InitialValuesAllowed (dimension : Std.Usize) (schema : policy_map.MapSchema) (forbidden : List Std.Usize) : Prop :=
  ∀ cell ∈ schema.initial.val, ∀ expression ∈ cell.values.val, InitialValueAllowed dimension forbidden expression

theorem initial_values_valid_spec (dimension : Std.Usize) (schema : policy_map.MapSchema)
    (forbidden : Slice Std.Usize) (hcount : schema.initial.val.length < Usize.max)
    (hvalues : ∀ cell ∈ schema.initial.val, cell.values.val.length < Usize.max)
    (hforbidden : forbidden.val.length < Usize.max) :
    policy_map_program.initial_values_valid dimension schema forbidden
      ⦃ result => result = true → InitialValuesAllowed dimension schema forbidden.val ⦄ := by
  unfold policy_map_program.initial_values_valid policy_map_program.initial_values_valid_loop0
  apply loop.spec_decr_nat
    (measure := fun s : Std.Usize × Bool => schema.initial.val.length - s.1.val)
    (inv := fun s => s.1.val ≤ schema.initial.val.length ∧ (s.2 = true →
      SourcePrefix (fun cell => ∀ expression ∈ cell.values.val, InitialValueAllowed dimension forbidden.val expression)
        schema.initial.val s.1.val))
  · rintro ⟨index, valid⟩ ⟨hile, hbefore⟩
    dsimp only at *
    unfold policy_map_program.initial_values_valid_loop0.body
    by_cases hlt : index < alloc.vec.Vec.len schema.initial
    · rw [ite_eq_left hlt]
      have hi : index.val < schema.initial.val.length := by simpa [alloc.vec.Vec.len] using hlt
      cases valid with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        apply WP.spec_bind (initial_cell_values_spec dimension schema.initial forbidden index hi true
          (hvalues _ (List.getElem_mem hi)) hforbidden)
        intro nextValid hnextValid
        apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
        intro next hn
        have hv : next.val = index.val + 1 := by simpa using hn
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro accepted
        rw [hv, source_prefix_succ _ _ _ hi]
        exact ⟨hbefore rfl, (hnextValid accepted).2⟩
    · rw [ite_eq_right hlt, spec_ok]
      have hend : index.val = schema.initial.val.length := by
        have : ¬index.val < schema.initial.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      intro accepted
      exact (source_prefix_all _ _).mp (by simpa only [hend] using hbefore accepted)
  · simp [SourcePrefix]

theorem original_values_loop_spec (program : policy_invariant.InvariantProgram)
    (declarations : alloc.vec.Vec policy_map_program.MapDeclaration) (forbidden : alloc.vec.Vec Std.Usize)
    (hcount : declarations.val.length < Usize.max)
    (hcells : ∀ declaration ∈ declarations.val, declaration.schema.initial.val.length < Usize.max)
    (hvalues : ∀ declaration ∈ declarations.val, ∀ cell ∈ declaration.schema.initial.val, cell.values.val.length < Usize.max)
    (hforbidden : forbidden.val.length < Usize.max) :
    policy_map_program.original_initial_values_valid_loop1 program declarations forbidden 0#usize true
      ⦃ result => result = true → ∀ declaration ∈ declarations.val,
        InitialValuesAllowed program.dimension declaration.schema forbidden.val ⦄ := by
  unfold policy_map_program.original_initial_values_valid_loop1
  apply loop.spec_decr_nat
    (measure := fun s : Std.Usize × Bool => declarations.val.length - s.1.val)
    (inv := fun s => s.1.val ≤ declarations.val.length ∧ (s.2 = true →
      SourcePrefix (fun declaration => InitialValuesAllowed program.dimension declaration.schema forbidden.val)
        declarations.val s.1.val))
  · rintro ⟨index, valid⟩ ⟨hile, hbefore⟩
    dsimp only at *
    unfold policy_map_program.original_initial_values_valid_loop1.body
    by_cases hlt : index < alloc.vec.Vec.len declarations
    · rw [ite_eq_left hlt]
      have hi : index.val < declarations.val.length := by simpa [alloc.vec.Vec.len] using hlt
      cases valid with
      | false => simp
      | true =>
        simp only [↓reduceIte, alloc.vec.Vec.index_slice_index]
        rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec declarations index hi), ok_bind]
        apply WP.spec_bind (initial_values_valid_spec program.dimension (declarations.val[index.val]'hi).schema
          (alloc.vec.Vec.deref forbidden) (hcells _ (List.getElem_mem hi)) (hvalues _ (List.getElem_mem hi))
          (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hforbidden))
        intro nextValid hnextValid
        apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
        intro next hn
        have hv : next.val = index.val + 1 := by simpa using hn
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro accepted
        rw [hv, source_prefix_succ _ _ _ hi]
        exact ⟨hbefore rfl, by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hnextValid accepted⟩
    · rw [ite_eq_right hlt, spec_ok]
      have hend : index.val = declarations.val.length := by
        have : ¬index.val < declarations.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      intro accepted
      exact (source_prefix_all _ _).mp (by simpa only [hend] using hbefore accepted)
  · simp [SourcePrefix]

theorem original_initial_values_valid_spec (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (hcount : maps.maps.val.length < Usize.max)
    (hevents : maps.events.val.length < Usize.max)
    (hmapcount : ∀ event ∈ maps.events.val, event.accesses.val.length < Usize.max)
    (haccesscount : ∀ event ∈ maps.events.val, ∀ accesses ∈ event.accesses.val, accesses.val.length < Usize.max)
    (hcells : ∀ declaration ∈ maps.maps.val, declaration.schema.initial.val.length < Usize.max)
    (hvalues : ∀ declaration ∈ maps.maps.val, ∀ cell ∈ declaration.schema.initial.val, cell.values.val.length < Usize.max)
    (hcapacity : (originalForbiddenCoordinates maps).length < Usize.max) :
    policy_map_program.original_initial_values_valid program maps ⦃ result => result = true →
      ∀ declaration ∈ maps.maps.val, InitialValuesAllowed program.dimension declaration.schema (originalForbiddenCoordinates maps) ⦄ := by
  have htotal : (programTemplateCoordinates maps).length +
      (maps.events.val.flatMap eventLookupCoordinates).length < Usize.max := by
    simpa only [originalForbiddenCoordinates, List.length_append] using hcapacity
  unfold policy_map_program.original_initial_values_valid
  apply WP.spec_bind (template_coordinates_spec maps hcount (by omega))
  intro templates htemplates
  apply WP.spec_bind (original_forbidden_coordinates_spec maps templates hevents hmapcount haccesscount
    (by simpa only [htemplates] using htotal))
  rintro ⟨declarations, forbidden⟩ ⟨rfl, hforbidden⟩
  dsimp only at hforbidden ⊢
  have hforbidden' : forbidden.val = originalForbiddenCoordinates maps := by
    simpa only [htemplates, originalForbiddenCoordinates] using hforbidden
  apply spec_mono (original_values_loop_spec program maps.maps forbidden hcount hcells hvalues
    (by simpa only [hforbidden'] using hcapacity))
  intro result hresult
  simpa only [hforbidden'] using hresult

end SemArb.Realization.PolicyMapInitialSource
