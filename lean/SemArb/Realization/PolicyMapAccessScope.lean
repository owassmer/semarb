import SemArb.Realization.PolicyMapIndependence

/-! Native lookup keys cannot name a proof-only template or another lookup value.
Increment expressions can read the source lookups but cannot read arbitrary cell templates. -/

set_option autoImplicit false
set_option maxHeartbeats 6000000

namespace SemArb.Realization.PolicyMapAccessScope

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.PolicyOperator
open SemArb.Realization.PolicyMapCoordinates SemArb.Realization.PolicyMapCollections
open SemArb.Realization.PolicyMapPremises SemArb.Realization.PolicyMapIndependence

def KeyIndependent (templates lookups : List Std.Usize) (expression : Expression) : Prop :=
  ExpressionIndependent templates expression ∧ ExpressionIndependent lookups expression

def AccessIndependent (templates lookups : List Std.Usize) (access : policy_map.MapAccess) : Prop :=
  (∀ expression ∈ access.key.val, KeyIndependent templates lookups expression) ∧
    ∀ expression ∈ access.increments.val, ExpressionIndependent templates expression

theorem access_keys_independent_spec (source : policy_map.MapAccess)
    (templates lookups : Slice Std.Usize) (initial : Bool)
    (hcount : source.key.val.length < Usize.max)
    (htemplates : templates.val.length < Usize.max) (hlookups : lookups.val.length < Usize.max) :
    policy_map_program.accesses_independent_loop0_loop0_loop0 templates lookups initial source 0#usize
      ⦃ result => result.2 = source.increments ∧ (result.1 = true → initial = true ∧
        ∀ expression ∈ source.key.val, KeyIndependent templates.val lookups.val expression) ⦄ := by
  unfold policy_map_program.accesses_independent_loop0_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun s : Bool × Std.Usize => source.key.val.length - s.2.val)
    (inv := fun s => s.2.val ≤ source.key.val.length ∧ (s.1 = true → initial = true ∧
      SourcePrefix (KeyIndependent templates.val lookups.val) source.key.val s.2.val))
  · rintro ⟨valid, index⟩ ⟨hile, hbefore⟩
    dsimp only at *
    unfold policy_map_program.accesses_independent_loop0_loop0_loop0.body
    by_cases hlt : index < alloc.vec.Vec.len source.key
    · rw [ite_eq_left hlt]
      have hi : index.val < source.key.val.length := by simpa [alloc.vec.Vec.len] using hlt
      cases valid with
      | false => simp
      | true =>
        simp only [↓reduceIte, alloc.vec.Vec.index_slice_index]
        rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec source.key index hi), ok_bind]
        apply WP.spec_bind (program_independent_spec (source.key.val[index.val]'hi) templates htemplates)
        intro noTemplate htemplate
        apply WP.spec_bind (program_independent_spec (source.key.val[index.val]'hi) lookups hlookups)
        intro noLookup hlookup
        apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
        intro next hn
        have hv : next.val = index.val + 1 := by simpa using hn
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro accepted
        have flags : noTemplate = true ∧ noLookup = true := by
          simpa only [Bool.and_eq_true] using accepted
        refine ⟨(hbefore rfl).1, ?_⟩
        rw [hv, source_prefix_succ _ _ _ hi]
        exact ⟨(hbefore rfl).2, htemplate.mp flags.1, hlookup.mp flags.2⟩
    · rw [ite_eq_right hlt, spec_ok]
      have hend : index.val = source.key.val.length := by
        have : ¬index.val < source.key.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      refine ⟨rfl, ?_⟩
      intro accepted
      exact ⟨(hbefore accepted).1, (source_prefix_all _ _).mp (by simpa only [hend] using (hbefore accepted).2)⟩
  · simp [SourcePrefix]

theorem access_increments_independent_spec (expressions : alloc.vec.Vec Expression)
    (templates : Slice Std.Usize) (initial : Bool)
    (hcount : expressions.val.length < Usize.max) (htemplates : templates.val.length < Usize.max) :
    policy_map_program.accesses_independent_loop0_loop0_loop1 templates initial expressions 0#usize
      ⦃ result => result = true → initial = true ∧
        ∀ expression ∈ expressions.val, ExpressionIndependent templates.val expression ⦄ := by
  have same : policy_map_program.accesses_independent_loop0_loop0_loop1 templates initial expressions 0#usize =
      policy_map_program.event_independent_loop0 templates expressions initial 0#usize := rfl
  rw [same]
  exact event_expressions_independent_spec expressions templates initial hcount htemplates

theorem map_accesses_independent_spec (accesses : alloc.vec.Vec (alloc.vec.Vec policy_map.MapAccess))
    (map : Std.Usize) (hm : map.val < accesses.val.length) (templates lookups : Slice Std.Usize) (initial : Bool)
    (hcount : (accesses.val[map.val]'hm).val.length < Usize.max)
    (hkeys : ∀ access ∈ (accesses.val[map.val]'hm).val, access.key.val.length < Usize.max)
    (hincrements : ∀ access ∈ (accesses.val[map.val]'hm).val, access.increments.val.length < Usize.max)
    (htemplates : templates.val.length < Usize.max) (hlookups : lookups.val.length < Usize.max) :
    policy_map_program.accesses_independent_loop0_loop0 accesses templates lookups map initial 0#usize
      ⦃ result => result = true → initial = true ∧
        ∀ access ∈ (accesses.val[map.val]'hm).val, AccessIndependent templates.val lookups.val access ⦄ := by
  unfold policy_map_program.accesses_independent_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun s : Bool × Std.Usize => (accesses.val[map.val]'hm).val.length - s.2.val)
    (inv := fun s => s.2.val ≤ (accesses.val[map.val]'hm).val.length ∧ (s.1 = true → initial = true ∧
      SourcePrefix (AccessIndependent templates.val lookups.val) (accesses.val[map.val]'hm).val s.2.val))
  · rintro ⟨valid, index⟩ ⟨hile, hbefore⟩
    dsimp only at *
    unfold policy_map_program.accesses_independent_loop0_loop0.body
    simp only [alloc.vec.Vec.index_slice_index]
    rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec accesses map hm), ok_bind]
    by_cases hlt : index < alloc.vec.Vec.len (accesses.val[map.val]'hm)
    · rw [ite_eq_left hlt]
      have hi : index.val < (accesses.val[map.val]'hm).val.length := by simpa [alloc.vec.Vec.len] using hlt
      cases valid with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec (accesses.val[map.val]'hm) index hi), ok_bind]
        apply WP.spec_bind (access_keys_independent_spec ((accesses.val[map.val]'hm).val[index.val]'hi)
          templates lookups true (hkeys _ (List.getElem_mem hi)) htemplates hlookups)
        rintro ⟨keysValid, increments⟩ ⟨rfl, hkeysResult⟩
        dsimp only at hkeysResult ⊢
        apply WP.spec_bind (access_increments_independent_spec ((accesses.val[map.val]'hm).val[index.val]'hi).increments
          templates keysValid (hincrements _ (List.getElem_mem hi)) htemplates)
        intro nextValid hincrementsResult
        apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
        intro next hn
        have hv : next.val = index.val + 1 := by simpa using hn
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro accepted
        refine ⟨(hbefore rfl).1, ?_⟩
        rw [hv, source_prefix_succ _ _ _ hi]
        exact ⟨(hbefore rfl).2, (hkeysResult (hincrementsResult accepted).1).2, (hincrementsResult accepted).2⟩
    · rw [ite_eq_right hlt, spec_ok]
      have hend : index.val = (accesses.val[map.val]'hm).val.length := by
        have : ¬index.val < (accesses.val[map.val]'hm).val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      intro accepted
      exact ⟨(hbefore accepted).1, (source_prefix_all _ _).mp (by simpa only [hend] using (hbefore accepted).2)⟩
  · simp [SourcePrefix]

def AccessesIndependent (event : policy_map_program.MapEvent) (templates lookups : List Std.Usize) : Prop :=
  ∀ accesses ∈ event.accesses.val, ∀ access ∈ accesses.val, AccessIndependent templates lookups access

theorem accesses_independent_spec (event : policy_map_program.MapEvent) (templates lookups : Slice Std.Usize)
    (hcount : event.accesses.val.length < Usize.max)
    (haccesses : ∀ accesses ∈ event.accesses.val, accesses.val.length < Usize.max)
    (hkeys : ∀ accesses ∈ event.accesses.val, ∀ access ∈ accesses.val, access.key.val.length < Usize.max)
    (hincrements : ∀ accesses ∈ event.accesses.val, ∀ access ∈ accesses.val, access.increments.val.length < Usize.max)
    (htemplates : templates.val.length < Usize.max) (hlookups : lookups.val.length < Usize.max) :
    policy_map_program.accesses_independent event templates lookups
      ⦃ result => result = true → AccessesIndependent event templates.val lookups.val ⦄ := by
  unfold policy_map_program.accesses_independent policy_map_program.accesses_independent_loop0
  apply loop.spec_decr_nat
    (measure := fun s : Std.Usize × Bool => event.accesses.val.length - s.1.val)
    (inv := fun s => s.1.val ≤ event.accesses.val.length ∧ (s.2 = true →
      SourcePrefix (fun accesses => ∀ access ∈ accesses.val, AccessIndependent templates.val lookups.val access)
        event.accesses.val s.1.val))
  · rintro ⟨index, valid⟩ ⟨hile, hbefore⟩
    dsimp only at *
    unfold policy_map_program.accesses_independent_loop0.body
    by_cases hlt : index < alloc.vec.Vec.len event.accesses
    · rw [ite_eq_left hlt]
      have hi : index.val < event.accesses.val.length := by simpa [alloc.vec.Vec.len] using hlt
      cases valid with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        apply WP.spec_bind (map_accesses_independent_spec event.accesses index hi templates lookups true
          (haccesses _ (List.getElem_mem hi)) (hkeys _ (List.getElem_mem hi)) (hincrements _ (List.getElem_mem hi))
          htemplates hlookups)
        intro nextValid hvalid
        apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
        intro next hn
        have hv : next.val = index.val + 1 := by simpa using hn
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro accepted
        rw [hv, source_prefix_succ _ _ _ hi]
        exact ⟨hbefore rfl, (hvalid accepted).2⟩
    · rw [ite_eq_right hlt, spec_ok]
      have hend : index.val = event.accesses.val.length := by
        have : ¬index.val < event.accesses.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      intro accepted
      exact (source_prefix_all _ _).mp (by simpa only [hend] using hbefore accepted)
  · simp [SourcePrefix]

end SemArb.Realization.PolicyMapAccessScope
