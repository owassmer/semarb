import SemArb.Realization.PolicyMapCollections

/-! The extracted declaration guard admits the original sorted inventory, every declared
cell predicate and aggregate expression, and one distinct source coordinate per aggregate.
All capacities below concern the supplied syntax and rational representation. -/

set_option autoImplicit false
set_option maxHeartbeats 6000000

namespace SemArb.Realization.PolicyMapDeclarations

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.PolicyOperator
open SemArb.Realization.PolicyInvariant SemArb.Realization.PolicyExpression
open SemArb.Realization.PolicyMapInitial SemArb.Realization.PolicyMapClaims
open SemArb.Realization.PolicyMapCoordinates SemArb.Realization.PolicyMapCollections

theorem declaration_predicates_valid_spec (program : policy_invariant.InvariantProgram)
    (schema : policy_map.MapSchema) (predicates : Slice Expression)
    (hcount : predicates.val.length < Usize.max)
    (hcapacity : (templateCoordinates program schema).length < Usize.max) :
    policy_map_program.declaration_predicates_valid program schema predicates
      ⦃ result => result = true → ∀ predicate ∈ predicates.val,
        TemplateEstablished program schema predicate ⦄ := by
  simpa only [policy_map_program.declaration_predicates_valid,
    policy_map_program.declaration_predicates_valid_loop,
    policy_map_program.declaration_predicates_valid_loop.body,
    policy_map.map_predicates_valid, policy_map.map_predicates_valid_loop,
    policy_map.map_predicates_valid_loop.body] using
    map_predicates_valid_spec program schema predicates hcount hcapacity

def aggregateCoordinates (declaration : policy_map_program.MapDeclaration) : List Std.Usize :=
  declaration.aggregates.val.map (fun aggregate => aggregate.coordinate)

def AggregateEstablished (program : policy_invariant.InvariantProgram)
    (schema : policy_map.MapSchema) (aggregate : policy_map.MapAggregate) : Prop :=
  aggregate.coordinate ∈ program.state.val ∧
    TemplateEstablished program schema aggregate.contribution

theorem declaration_aggregates_valid_spec (program : policy_invariant.InvariantProgram)
    (declaration : policy_map_program.MapDeclaration) (coordinates : alloc.vec.Vec Std.Usize)
    (_hcount : declaration.aggregates.val.length < Usize.max)
    (hcapacity : coordinates.val.length + declaration.aggregates.val.length < Usize.max)
    (htemplate : (templateCoordinates program declaration.schema).length < Usize.max) :
    policy_map_program.declaration_aggregates_valid program declaration coordinates
      ⦃ result => result.1 = true →
        result.2.val = coordinates.val ++ aggregateCoordinates declaration ∧
        ∀ aggregate ∈ declaration.aggregates.val, AggregateEstablished program declaration.schema aggregate ⦄ := by
  have hstate : program.state.val.length < Usize.max := by
    simp only [templateCoordinates, List.length_append] at htemplate
    omega
  unfold policy_map_program.declaration_aggregates_valid policy_map_program.declaration_aggregates_valid_loop
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec Std.Usize × Std.Usize × Bool => declaration.aggregates.val.length - s.2.1.val)
    (inv := fun s => s.2.1.val ≤ declaration.aggregates.val.length ∧ (s.2.2 = true →
      s.1.val = coordinates.val ++ (declaration.aggregates.val.take s.2.1.val).map (fun aggregate => aggregate.coordinate) ∧
      SourcePrefix (AggregateEstablished program declaration.schema) declaration.aggregates.val s.2.1.val))
  · rintro ⟨current, index, valid⟩ ⟨hile, hbefore⟩
    dsimp only at *
    unfold policy_map_program.declaration_aggregates_valid_loop.body
    by_cases hlt : index < alloc.vec.Vec.len declaration.aggregates
    · rw [ite_eq_left hlt]
      have hi : index.val < declaration.aggregates.val.length := by simpa [alloc.vec.Vec.len] using hlt
      cases valid with
      | false => simp
      | true =>
        simp only [↓reduceIte, alloc.vec.Vec.index_slice_index]
        rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec declaration.aggregates index hi), ok_bind]
        apply WP.spec_bind (program_contains_spec (alloc.vec.Vec.deref program.state)
          (declaration.aggregates.val[index.val]'hi).coordinate
          (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hstate))
        intro coordinateValid hcoordinate
        apply WP.spec_bind (map_template_valid_spec program declaration.schema
          (declaration.aggregates.val[index.val]'hi).contribution htemplate)
        intro expressionValid hexpression
        apply WP.spec_bind (alloc.vec.Vec.push_spec current (declaration.aggregates.val[index.val]'hi).coordinate
          (by rw [(hbefore rfl).1]; simp only [List.length_append, List.length_map, List.length_take]; omega))
        intro next hnext
        apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
        intro index1 hindex1
        have hv : index1.val = index.val + 1 := by simpa using hindex1
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro accepted
        have flags : coordinateValid = true ∧ expressionValid = true := by
          simpa only [Bool.and_eq_true] using accepted
        refine ⟨?_, ?_⟩
        · simp only [hnext, (hbefore rfl).1, hv, List.take_succ_eq_append_getElem hi,
            List.map_append, List.map_singleton, List.append_assoc]
        · rw [hv, source_prefix_succ _ _ _ hi]
          refine ⟨(hbefore rfl).2, ?_, hexpression flags.2⟩
          simpa only [alloc.vec.Vec.deref, Slice.from_val] using hcoordinate.mp flags.1
    · rw [ite_eq_right hlt, spec_ok]
      have hend : index.val = declaration.aggregates.val.length := by
        have : ¬index.val < declaration.aggregates.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      intro accepted
      refine ⟨?_, (source_prefix_all _ _).mp ?_⟩
      · simpa only [hend, List.take_length, aggregateCoordinates] using (hbefore accepted).1
      · simpa only [hend] using (hbefore accepted).2
  · simp [SourcePrefix]

def DeclarationEstablished (program : policy_invariant.InvariantProgram)
    (declaration : policy_map_program.MapDeclaration) (predicates : alloc.vec.Vec Expression) : Prop :=
  InitialValid declaration.schema ∧
    (∀ predicate ∈ predicates.val, TemplateEstablished program declaration.schema predicate) ∧
    ∀ aggregate ∈ declaration.aggregates.val, AggregateEstablished program declaration.schema aggregate

def DeclarationPrefix (program : policy_invariant.InvariantProgram) (maps : policy_map_program.MapProgram)
    (witness : policy_map_program.MapInvariantWitness) (count : Nat) : Prop :=
  ∀ (index : Nat) (hi : index < maps.maps.val.length) (hp : index < witness.predicates.val.length),
    index < count → DeclarationEstablished program (maps.maps.val[index]'hi) (witness.predicates.val[index]'hp)

theorem declaration_prefix_succ (program : policy_invariant.InvariantProgram) (maps : policy_map_program.MapProgram)
    (witness : policy_map_program.MapInvariantWitness) (count : Nat)
    (hi : count < maps.maps.val.length) (hp : count < witness.predicates.val.length) :
    DeclarationPrefix program maps witness (count + 1) ↔
      DeclarationPrefix program maps witness count ∧
      DeclarationEstablished program (maps.maps.val[count]'hi) (witness.predicates.val[count]'hp) := by
  constructor
  · intro before
    exact ⟨fun index hm hw hn => before index hm hw (by omega), before count hi hp (by omega)⟩
  · rintro ⟨before, current⟩ index hm hw hn
    by_cases heq : index = count
    · subst index
      exact current
    · exact before index hm hw (by omega)

def allAggregateCoordinates (maps : policy_map_program.MapProgram) : List Std.Usize :=
  maps.maps.val.flatMap aggregateCoordinates

structure DeclarationSourceStorage (program : policy_invariant.InvariantProgram) (maps : policy_map_program.MapProgram)
    (witness : policy_map_program.MapInvariantWitness) : Prop where
  maps_count : maps.maps.val.length < Usize.max
  initial_count : ∀ declaration ∈ maps.maps.val, declaration.schema.initial.val.length < Usize.max
  key_count : ∀ declaration ∈ maps.maps.val, ∀ cell ∈ declaration.schema.initial.val, cell.key.val.length < Usize.max
  key_wf : ∀ declaration ∈ maps.maps.val, ∀ cell ∈ declaration.schema.initial.val, ∀ value ∈ cell.key.val, QWF value
  key_limbs : ∀ declaration ∈ maps.maps.val, ∀ left ∈ declaration.schema.initial.val,
    ∀ right ∈ declaration.schema.initial.val, ∀ a ∈ left.key.val, ∀ b ∈ right.key.val,
      qLimbs a + qLimbs b < Usize.max
  template_count : ∀ declaration ∈ maps.maps.val, (templateCoordinates program declaration.schema).length < Usize.max
  predicate_count : ∀ predicates ∈ witness.predicates.val, predicates.val.length < Usize.max
  aggregate_count : ∀ declaration ∈ maps.maps.val, declaration.aggregates.val.length < Usize.max
  all_aggregate_count : (allAggregateCoordinates maps).length < Usize.max

structure DeclarationStorage (program : policy_invariant.InvariantProgram) (maps : policy_map_program.MapProgram)
    (witness : policy_map_program.MapInvariantWitness) : Prop extends DeclarationSourceStorage program maps witness where
  predicates_count : witness.predicates.val.length = maps.maps.val.length

theorem declarations_valid_loop_spec (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (storage : DeclarationStorage program maps witness) :
    policy_map_program.declarations_valid_loop program maps witness 0#usize true (alloc.vec.Vec.new Std.Usize)
      ⦃ result => result.1 = true →
        DeclarationPrefix program maps witness maps.maps.val.length ∧ result.2.val = allAggregateCoordinates maps ⦄ := by
  unfold policy_map_program.declarations_valid_loop
  apply loop.spec_decr_nat
    (measure := fun s : Std.Usize × Bool × alloc.vec.Vec Std.Usize => maps.maps.val.length - s.1.val)
    (inv := fun s => s.1.val ≤ maps.maps.val.length ∧ (s.2.1 = true →
      DeclarationPrefix program maps witness s.1.val ∧
      s.2.2.val = (maps.maps.val.take s.1.val).flatMap aggregateCoordinates))
  · rintro ⟨index, valid, aggregates⟩ ⟨hile, hbefore⟩
    dsimp only at *
    unfold policy_map_program.declarations_valid_loop.body
    by_cases hlt : index < alloc.vec.Vec.len maps.maps
    · rw [ite_eq_left hlt]
      have hi : index.val < maps.maps.val.length := by simpa [alloc.vec.Vec.len] using hlt
      have hp : index.val < witness.predicates.val.length := by rw [storage.predicates_count]; exact hi
      have hmem := List.getElem_mem hi
      cases valid with
      | false => simp
      | true =>
        simp only [↓reduceIte, alloc.vec.Vec.index_slice_index]
        rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec maps.maps index hi), ok_bind]
        apply WP.spec_bind (map_initial_valid_spec (maps.maps.val[index.val]'hi).schema
          (storage.initial_count _ hmem) (storage.key_count _ hmem)
          (storage.key_wf _ hmem) (storage.key_limbs _ hmem))
        intro initialValid hinitial
        rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec witness.predicates index hp), ok_bind]
        apply WP.spec_bind (declaration_predicates_valid_spec program (maps.maps.val[index.val]'hi).schema
          (alloc.vec.Vec.deref (witness.predicates.val[index.val]'hp))
          (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using storage.predicate_count _ (List.getElem_mem hp))
          (storage.template_count _ hmem))
        intro predicatesValid hpredicates
        have bound := flat_map_prefix_bound maps.maps.val aggregateCoordinates index.val hi
        have htotal := storage.all_aggregate_count
        unfold allAggregateCoordinates at htotal
        simp only [aggregateCoordinates, List.length_map] at bound
        apply WP.spec_bind (declaration_aggregates_valid_spec program (maps.maps.val[index.val]'hi) aggregates
          (storage.aggregate_count _ hmem)
          (by rw [(hbefore rfl).2]; exact lt_of_le_of_lt bound htotal)
          (storage.template_count _ hmem))
        rintro ⟨aggregatesValid, nextAggregates⟩ haggregates
        dsimp only at haggregates ⊢
        apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by have := storage.maps_count; simp; omega))
        intro next hn
        have hv : next.val = index.val + 1 := by simpa using hn
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro accepted
        have flags : (initialValid = true ∧ predicatesValid = true) ∧ aggregatesValid = true := by
          simpa only [Bool.and_eq_true] using accepted
        have initialFlags := flags.1
        refine ⟨?_, ?_⟩
        · rw [hv, declaration_prefix_succ _ _ _ _ hi hp]
          refine ⟨(hbefore rfl).1, hinitial.mp initialFlags.1, ?_, (haggregates flags.2).2⟩
          simpa only [alloc.vec.Vec.deref, Slice.from_val] using hpredicates initialFlags.2
        · simp only [(haggregates flags.2).1, (hbefore rfl).2, hv,
            List.take_succ_eq_append_getElem hi, List.flatMap_append, List.flatMap_singleton]
    · rw [ite_eq_right hlt, spec_ok]
      have hend : index.val = maps.maps.val.length := by
        have : ¬index.val < maps.maps.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      intro accepted
      simpa only [hend, List.take_length, allAggregateCoordinates] using hbefore accepted
  · simp [DeclarationPrefix]

def AggregateCoordinatesDistinct (dimension : Std.Usize) (coordinates : List Std.Usize) : Prop :=
  ∀ index, index < coordinates.length → coordinates.getD index 0#usize < dimension ∧
    ∀ previous, previous < index → coordinates.getD index 0#usize ≠ coordinates.getD previous 0#usize

structure DeclarationsEstablished (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness) : Prop where
  declarations : DeclarationPrefix program maps witness maps.maps.val.length
  aggregates_distinct : AggregateCoordinatesDistinct program.dimension (allAggregateCoordinates maps)

theorem declarations_valid_spec (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (storage : DeclarationStorage program maps witness) :
    policy_map_program.declarations_valid program maps witness
      ⦃ result => result = true → DeclarationsEstablished program maps witness ⦄ := by
  unfold policy_map_program.declarations_valid
  apply WP.spec_bind (declarations_valid_loop_spec program maps witness storage)
  rintro ⟨valid, aggregates⟩ hvalid
  dsimp only at hvalid ⊢
  cases valid with
  | false => simp
  | true =>
    apply spec_mono (state_indices_valid_spec program.dimension (alloc.vec.Vec.deref aggregates)
      (by simpa only [alloc.vec.Vec.deref, Slice.from_val, (hvalid rfl).2] using storage.all_aggregate_count))
    intro result hresult accepted
    refine ⟨(hvalid rfl).1, ?_⟩
    simpa only [StatePrefix, alloc.vec.Vec.deref, Slice.from_val, (hvalid rfl).2,
      AggregateCoordinatesDistinct] using hresult.mp accepted

end SemArb.Realization.PolicyMapDeclarations
