import SemArb.Realization.PolicyMapSubstitution
import SemArb.Realization.PolicyMapSuccessor
import SemArb.Realization.PolicyResidualAlgebra

/-! Native aggregate value is a sum over unique evaluated keys. The executable first-key
indicator selects a representative without discarding repeated increments, and the frame
obligation retains the complete successor global state for untouched cells. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace SemArb.Realization.PolicyMapAggregate

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.PolicyOperator
open SemArb.Realization.PolicyInvariant SemArb.Realization.PolicyMapSubstitution
open SemArb.Realization.PolicyEventUpdate SemArb.Realization.PolicySubstitution
open SemArb.Realization.PolicyMapCoordinates SemArb.Realization.PolicyMapSuccessor
open SemArb.Realization.PolicyResidual (FirstKey first_key_representative)
open scoped BigOperators

attribute [local instance] Classical.propDecidable

noncomputable def firstIndices {Key : Type} (key : Nat → Key) (count : Nat) : Finset Nat :=
  (Finset.range count).filter (FirstKey key)

theorem first_key_unique {Key : Type} (key : Nat → Key) (left right : Nat)
    (hl : FirstKey key left) (hr : FirstKey key right) (same : key left = key right) : left = right := by
  by_contra different
  by_cases earlier : left < right
  · exact hr ⟨left, earlier, same⟩
  · exact hl ⟨right, by omega, same.symm⟩

theorem first_indices_image {Key : Type} [DecidableEq Key] (key : Nat → Key) (count : Nat) :
    (firstIndices key count).image key = (Finset.range count).image key := by
  ext value
  constructor
  · intro member
    obtain ⟨index, hindex, same⟩ := Finset.mem_image.mp member
    exact Finset.mem_image.mpr ⟨index, (Finset.mem_filter.mp hindex).1, same⟩
  · intro member
    obtain ⟨index, hindex, same⟩ := Finset.mem_image.mp member
    obtain ⟨first, hfirst, hkey, hminimal, _⟩ := first_key_representative key count index
      (Finset.mem_range.mp hindex)
    exact Finset.mem_image.mpr ⟨first, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hfirst, hminimal⟩, hkey.trans same⟩

/-- The indicator emitted for each original access counts the value of each native key
once. A key with two original updates still has two increments in its successor value. -/
theorem sum_first_values {Key : Type} [DecidableEq Key] (key : Nat → Key)
    (value : Key → ℚ) (count : Nat) :
    (∑ index ∈ Finset.range count, if FirstKey key index then value (key index) else 0) =
      ∑ native ∈ (Finset.range count).image key, value native := by
  calc
    _ = ∑ index ∈ firstIndices key count, value (key index) := by
      simp [firstIndices, Finset.sum_filter]
    _ = ∑ native ∈ (firstIndices key count).image key, value native := by
      symm
      apply Finset.sum_image
      intro left hl right hr same
      exact first_key_unique key left right (Finset.mem_filter.mp hl).2
        (Finset.mem_filter.mp hr).2 same
    _ = _ := by rw [first_indices_image]

/-- Once the untouched-cell frame is established, the unique-key sum emitted by the
constructor is the change of the entire owned aggregate, with no assumption of zero old
values and no omission of global mark or exchange-rate changes. -/
theorem aggregate_change_from_first {Key : Type} [DecidableEq Key] (owned : Finset Key)
    (key : Nat → Key) (count : Nat) (before after : Key → ℚ)
    (included : (Finset.range count).image key ⊆ owned)
    (frame : ∀ native ∈ owned, native ∉ (Finset.range count).image key → after native = before native) :
    (∑ native ∈ owned, after native) - (∑ native ∈ owned, before native) =
      ∑ index ∈ Finset.range count,
        if FirstKey key index then after (key index) - before (key index) else 0 := by
  rw [sum_first_values key (fun native => after native - before native) count]
  exact SemArb.World.PolicyMap.aggregate_change owned ((Finset.range count).image key)
    included before after frame

noncomputable def aggregateChangeAt (dimension : Std.Usize)
    (source : policy_invariant.InvariantEvent) (hwf : TransitionWF source.transition)
    (schema : policy_map.MapSchema) (accesses : List policy_map.MapAccess) (predicate : Expression)
    (index : Nat) (env : Std.Usize → ℚ) : ℚ :=
  if hi : index < accesses.length then
    let chosen := accesses[index]'hi
    if NewKeyPrefix accesses chosen index env then
      expressionValue predicate (cellEnvironment schema
        (fun component => expressionValue (expressionAt chosen.key.val component) env)
        (fun component => nextComponentValue accesses chosen component accesses.length env)
        (nativeEnvironment dimension source hwf env)) -
      expressionValue predicate (lookupEnvironment dimension schema chosen env)
    else 0
  else 0

noncomputable def aggregatePrefixValue (dimension : Std.Usize)
    (source : policy_invariant.InvariantEvent) (hwf : TransitionWF source.transition)
    (schema : policy_map.MapSchema) (accesses : List policy_map.MapAccess) (predicate : Expression)
    (count : Nat) (env : Std.Usize → ℚ) : ℚ :=
  ∑ index ∈ Finset.range count, aggregateChangeAt dimension source hwf schema accesses predicate index env

def aggregateCostAt (B : Nat) (source : policy_invariant.InvariantEvent)
    (accesses : List policy_map.MapAccess) (predicate : Expression) (index : Nat) : Nat :=
  if hi : index < accesses.length then
    let chosen := accesses[index]'hi
    firstKeyCost B accesses chosen index +
      expressionCost (selectedSubstitutionCost B source accesses chosen) predicate +
      lookupPredicateCost B chosen predicate + 4
  else 0

def aggregateSourceCost (B : Nat) (source : policy_invariant.InvariantEvent)
    (accesses : List policy_map.MapAccess) (predicate : Expression) (count : Nat) : Nat :=
  1 + ∑ index ∈ Finset.range count, aggregateCostAt B source accesses predicate index

def AggregateResult (program : policy_invariant.InvariantProgram)
    (source : policy_invariant.InvariantEvent) (hwf : TransitionWF source.transition)
    (schema : policy_map.MapSchema) (accesses : Slice policy_map.MapAccess)
    (predicate : Expression) (B : Nat) : opt.Opt Expression → Prop
  | .None => True
  | .Some output =>
      (∃ coordinates, CoordinatesEstablished program.dimension (alloc.vec.Vec.deref program.state)
        schema accesses coordinates) ∧
      Represents output (aggregatePrefixValue program.dimension source hwf schema accesses.val predicate accesses.val.length) ∧
      expressionCost B output ≤ aggregateSourceCost B source accesses.val predicate accesses.val.length

/-- Actual extracted aggregation retains the entire original event and counts each exact
native key once. The bound concerns the source AST storage, not a financial state ceiling. -/
theorem map_aggregate_change_spec (program : policy_invariant.InvariantProgram) (event : Std.Usize)
    (hevent : event.val < program.events.val.length)
    (hwf : TransitionWF (program.events.val[event.val]'hevent).transition)
    (schema : policy_map.MapSchema) (accesses : Slice policy_map.MapAccess)
    (predicate : Expression) (B : Nat) (hpredicate : ScalarExprWF predicate)
    (haccesses : ∀ access ∈ accesses.val, AccessRepresentation access)
    (hdimension : program.dimension.val < Usize.max) (hlen : accesses.val.length < Usize.max)
    (hlayout : (mapLayout program.state.val schema accesses.val).length < Usize.max)
    (hupdated : (program.events.val[event.val]'hevent).updated.val.length < Usize.max)
    (hpaths : ∀ path ∈ (program.events.val[event.val]'hevent).transition.coordinates.val,
      path.postings.val.length < Usize.max) :
    policy_map.map_aggregate_change program event schema accesses predicate ⦃ result =>
      AggregateResult program (program.events.val[event.val]'hevent) hwf schema accesses predicate B result ⦄ := by
  have hlength : program.state.val.length + schema.key.val.length + schema.values.val.length +
      (lookupCoordinates accesses.val).length < Usize.max := by
    simpa only [mapLayout, List.length_append] using hlayout
  unfold policy_map.map_aggregate_change
  apply WP.spec_bind (map_coordinates_spec program.dimension (alloc.vec.Vec.deref program.state)
    schema accesses hlen (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hlayout))
  intro coordinateResult hcoordinates
  cases coordinateResult with
  | None => simp [AggregateResult]
  | Some coordinates =>
    apply WP.spec_bind q_zero_spec
    rintro zero ⟨hzero, hzwf, hzsize⟩
    simp only [constant_expression_eq, ok_bind]
    unfold policy_map.map_aggregate_change_loop
    apply loop.spec_decr_nat
      (measure := fun s : Expression × Std.Usize => accesses.val.length - s.2.val)
      (inv := fun s => s.2.val ≤ accesses.val.length ∧
        Represents s.1 (aggregatePrefixValue program.dimension (program.events.val[event.val]'hevent)
          hwf schema accesses.val predicate s.2.val) ∧
        expressionCost B s.1 ≤ aggregateSourceCost B (program.events.val[event.val]'hevent)
          accesses.val predicate s.2.val)
    · rintro ⟨current, index⟩ ⟨hile, hcurrent, hcurrentCost⟩
      dsimp only at *
      unfold policy_map.map_aggregate_change_loop.body
      by_cases hlt : index < Slice.len accesses
      · rw [ite_eq_left hlt]
        have hi : index.val < accesses.val.length := by simpa [Slice.len] using hlt
        rw [eq_ok_of_spec_eq (Slice.index_usize_spec accesses index hi)]
        simp only [ok_bind]
        have hchosen := hcoordinates.access_shapes _ (List.getElem_mem hi)
        apply WP.spec_bind (values_at_spec (accesses.val[index.val]'hi) (by rw [hchosen.2.1]; omega))
        intro values hvalues
        have hlookups := values_at_resources (accesses.val[index.val]'hi) values hvalues B
        apply WP.spec_bind (identity_spec program.dimension hdimension)
        intro identity hidentity
        have hkeyindices : ∀ coordinate ∈ schema.key.val, coordinate.val < identity.val.length := by
          intro coordinate member
          rw [hidentity.1]
          exact coordinates_member_bound _ _ _ _ _ hcoordinates coordinate
            (by simp [mapLayout, alloc.vec.Vec.deref, Slice.from_val, member])
        have hvalueindices : ∀ coordinate ∈ schema.values.val, coordinate.val < identity.val.length := by
          intro coordinate member
          rw [hidentity.1]
          exact coordinates_member_bound _ _ _ _ _ hcoordinates coordinate
            (by simp [mapLayout, alloc.vec.Vec.deref, Slice.from_val, member])
        apply WP.spec_bind (bind_map_cell_spec schema (alloc.vec.Vec.deref (accesses.val[index.val]'hi).key)
          (alloc.vec.Vec.deref values) identity
          (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hchosen.1.symm)
          (by simpa only [alloc.vec.Vec.deref, Slice.from_val, hlookups.1] using hchosen.2.1.symm)
          hkeyindices hvalueindices
          (by simp only [alloc.vec.Vec.deref, Slice.from_val, hchosen.1]; omega)
          (by simp only [alloc.vec.Vec.deref, Slice.from_val, hlookups.1, hchosen.2.1]; omega))
        intro boundResult hbound
        simp only [alloc.vec.Vec.deref, Slice.from_val] at hbound
        cases boundResult with
        | None => exact False.elim hbound
        | Some binding =>
          have hbinding := lookup_binding_result program.dimension schema (accesses.val[index.val]'hi) B
            identity values binding hidentity hvalues (haccesses _ (List.getElem_mem hi)).1 hbound
            hchosen.1.symm hchosen.2.1.symm hkeyindices hvalueindices
          apply WP.spec_bind (substitute_expression_spec predicate (alloc.vec.Vec.deref binding)
            hpredicate (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hbinding.wf)
            B (lookupSubstitutionCost B (accesses.val[index.val]'hi))
            (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hbinding.cost))
          intro beforeResult hbefore
          cases beforeResult with
          | None => simp [AggregateResult]
          | Some before =>
            apply WP.spec_bind (map_event_predicate_spec program event hevent hwf schema accesses
              (.Some index) predicate B hpredicate haccesses hdimension hlen hlayout hupdated hpaths)
            intro afterResult hafter
            cases afterResult with
            | None => simp [AggregateResult]
            | Some after =>
              apply WP.spec_bind (first_key_spec accesses index B hi
                (by
                  intro access member
                  have hshape := hcoordinates.access_shapes access member
                  exact ⟨(haccesses access member).1, hshape.1.trans hchosen.1.symm⟩)
                hlen (by rw [hchosen.1]; omega))
              intro firstResult hfirst
              cases firstResult with
              | None => exact False.elim hfirst
              | Some first =>
                simp only [subtract_expression_eq, ok_bind, multiply_eq, add_expression_eq]
                apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
                intro next hnext
                have hn : next.val = index.val + 1 := by simpa using hnext
                rw [spec_ok]
                dsimp only
                refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
                · refine represents_congr _ _ _ (represents_add _ _ _ _ hcurrent
                    (FeeExpression.represents_multiply _ _ _ _ hfirst.1
                      (represents_subtract _ _ _ _ hafter.2.2.2.1 hbefore.1))) ?_
                  intro env
                  rw [deref_input_environment binding _ hbinding.wf env, hbinding.environment env]
                  simp only [hn, aggregatePrefixValue, Finset.sum_range_succ, aggregateChangeAt,
                    dite_eq_left hi, eventEnvironment]
                  by_cases firstKey : NewKeyPrefix accesses.val (accesses.val[index.val]'hi) index.val env
                  · simp only [firstKey, ite_true, one_mul]
                  · simp only [firstKey, ite_false, zero_mul, add_zero]
                · have hafterCost := hafter.2.2.2.2
                  have hbeforeCost := hbefore.2
                  have hfirstCost := hfirst.2
                  simp only [eventPredicateCost, dite_eq_left hi] at hafterCost
                  rw [hn]
                  simp only [expressionCost, aggregateSourceCost, Finset.sum_range_succ,
                    aggregateCostAt, dite_eq_left hi, lookupPredicateCost] at *
                  omega
      · rw [ite_eq_right hlt, spec_ok]
        have hend : index.val = accesses.val.length := by
          have : ¬index.val < accesses.val.length := by simpa [Slice.len] using hlt
          omega
        exact ⟨⟨coordinates, hcoordinates⟩, by simpa only [hend] using hcurrent,
          by simpa only [hend] using hcurrentCost⟩
    · refine ⟨by simp, ?_, ?_⟩
      · refine represents_congr _ _ _ (FeeExpression.represents_constant zero hzwf) ?_
        intro env
        simp [aggregatePrefixValue, hzero]
      · simp only [expressionCost, aggregateSourceCost]
        simp [hzsize]

theorem override_values_congr (coordinates : List Std.Usize) (left right : Nat → ℚ)
    (original : Std.Usize → ℚ) (count : Nat)
    (same : ∀ index, index < count → left index = right index) :
    overrideValues coordinates left original count = overrideValues coordinates right original count := by
  induction count with
  | zero => rfl
  | succ count ih =>
    funext coordinate
    simp only [overrideValues, same count (by omega), ih (fun index hi => same index (by omega))]

theorem cell_environment_congr (schema : policy_map.MapSchema) (leftKey rightKey leftValue rightValue : Nat → ℚ)
    (globals : Std.Usize → ℚ)
    (keys : ∀ component, component < schema.key.val.length → leftKey component = rightKey component)
    (values : ∀ component, component < schema.values.val.length → leftValue component = rightValue component) :
    cellEnvironment schema leftKey leftValue globals = cellEnvironment schema rightKey rightValue globals := by
  unfold cellEnvironment
  rw [override_values_congr schema.key.val leftKey rightKey globals schema.key.val.length keys,
    override_values_congr schema.values.val leftValue rightValue _ schema.values.val.length values]

theorem key_value_component (key : List Expression) (env : Std.Usize → ℚ) (component : Nat)
    (hc : component < key.length) :
    expressionValue (expressionAt key component) env = (keyValues key env).getD component 0 := by
  have hkv : component < (keyValues key env).length := by simpa [keyValues] using hc
  rw [expressionAt, List.getD_eq_getElem _ _ hc, List.getD_eq_getElem _ _ hkv]
  simp only [keyValues, List.getElem_map]

noncomputable def nativeKeyAt (accesses : List policy_map.MapAccess) (env : Std.Usize → ℚ)
    (index : Nat) : List ℚ :=
  if hi : index < accesses.length then keyValues (accesses[index]'hi).key.val env else []

theorem new_key_is_first (accesses : List policy_map.MapAccess) (index : Nat)
    (hi : index < accesses.length) (env : Std.Usize → ℚ) :
    NewKeyPrefix accesses (accesses[index]'hi) index env ↔ FirstKey (nativeKeyAt accesses env) index := by
  constructor
  · intro fresh
    rintro ⟨earlier, he, same⟩
    have hen : earlier < accesses.length := by omega
    have different := fresh earlier he
    rw [List.getD_eq_getElem _ _ hen] at different
    apply different
    simpa only [nativeKeyAt, dite_eq_left hi, dite_eq_left hen] using same.symm
  · intro first earlier he
    have hen : earlier < accesses.length := by omega
    rw [List.getD_eq_getElem _ _ hen]
    intro same
    exact first ⟨earlier, he, by simpa only [nativeKeyAt, dite_eq_left hi, dite_eq_left hen] using same.symm⟩

noncomputable def cellContribution (schema : policy_map.MapSchema) (predicate : Expression)
    (globals : Std.Usize → ℚ) (key : List ℚ) (values : Nat → ℚ) : ℚ :=
  expressionValue predicate (cellEnvironment schema (fun component => key.getD component 0) values globals)

theorem lookup_environment_native (dimension : Std.Usize) (schema : policy_map.MapSchema)
    (accesses : List policy_map.MapAccess) (chosen : policy_map.MapAccess)
    (original : SemArb.World.PolicyMap.State (List ℚ) Nat) (env : Std.Usize → ℚ)
    (hchosen : chosen ∈ accesses)
    (hshape : PolicyMapCoordinates.AccessShape schema.key schema.values chosen)
    (hlookup : LookupCorrespondence original accesses env) :
    lookupEnvironment dimension schema chosen env = cellEnvironment schema
      (fun component => (keyValues chosen.key.val env).getD component 0)
      (original (keyValues chosen.key.val env)) (dimensionEnvironment dimension env) := by
  apply cell_environment_congr
  · intro component hc
    exact key_value_component chosen.key.val env component (by rw [hshape.1]; exact hc)
  · intro component hc
    exact hlookup chosen hchosen component (by rw [hshape.2.1]; exact hc)

theorem successor_environment_native (dimension : Std.Usize)
    (source : policy_invariant.InvariantEvent) (hwf : TransitionWF source.transition)
    (schema : policy_map.MapSchema) (accesses : List policy_map.MapAccess) (chosen : policy_map.MapAccess)
    (original : SemArb.World.PolicyMap.State (List ℚ) Nat) (env : Std.Usize → ℚ)
    (hchosen : chosen ∈ accesses)
    (hshape : PolicyMapCoordinates.AccessShape schema.key schema.values chosen)
    (hlookup : LookupCorrespondence original accesses env) :
    cellEnvironment schema (fun component => expressionValue (expressionAt chosen.key.val component) env)
      (fun component => nextComponentValue accesses chosen component accesses.length env)
      (nativeEnvironment dimension source hwf env) =
    cellEnvironment schema (fun component => (keyValues chosen.key.val env).getD component 0)
      (SemArb.World.PolicyMap.next original (nativeUpdates accesses env) (keyValues chosen.key.val env))
      (nativeEnvironment dimension source hwf env) := by
  apply cell_environment_congr
  · intro component hc
    exact key_value_component chosen.key.val env component (by rw [hshape.1]; exact hc)
  · intro component hc
    exact next_component_value_eq_native original accesses chosen component env hchosen
      (by rw [hshape.2.1]; exact hc) hlookup

/-- The generated aggregate expression is a sum over unique native keys of the actual
map's simultaneous value change, rather than a sum over access slots. -/
theorem aggregate_prefix_native (dimension : Std.Usize)
    (source : policy_invariant.InvariantEvent) (hwf : TransitionWF source.transition)
    (schema : policy_map.MapSchema) (accesses : List policy_map.MapAccess) (predicate : Expression)
    (original : SemArb.World.PolicyMap.State (List ℚ) Nat) (env : Std.Usize → ℚ)
    (hshapes : ∀ access ∈ accesses, PolicyMapCoordinates.AccessShape schema.key schema.values access)
    (hlookup : LookupCorrespondence original accesses env) :
    aggregatePrefixValue dimension source hwf schema accesses predicate accesses.length env =
      ∑ key ∈ (Finset.range accesses.length).image (nativeKeyAt accesses env),
        (cellContribution schema predicate (nativeEnvironment dimension source hwf env) key
          (SemArb.World.PolicyMap.next original (nativeUpdates accesses env) key) -
        cellContribution schema predicate (dimensionEnvironment dimension env) key (original key)) := by
  rw [← sum_first_values (nativeKeyAt accesses env) (fun key =>
    cellContribution schema predicate (nativeEnvironment dimension source hwf env) key
      (SemArb.World.PolicyMap.next original (nativeUpdates accesses env) key) -
    cellContribution schema predicate (dimensionEnvironment dimension env) key (original key)) accesses.length]
  unfold aggregatePrefixValue
  apply Finset.sum_congr rfl
  intro index hindex
  have hi := Finset.mem_range.mp hindex
  simp only [aggregateChangeAt, dite_eq_left hi, ← new_key_is_first accesses index hi env]
  by_cases first : NewKeyPrefix accesses (accesses[index]'hi) index env
  · simp only [first, ite_true, nativeKeyAt, dite_eq_left hi]
    rw [lookup_environment_native dimension schema accesses (accesses[index]'hi) original env
      (List.getElem_mem hi) (hshapes _ (List.getElem_mem hi)) hlookup,
      successor_environment_native dimension source hwf schema accesses (accesses[index]'hi) original env
        (List.getElem_mem hi) (hshapes _ (List.getElem_mem hi)) hlookup]
    rfl
  · simp [first]

def FullAggregateResult (program : policy_invariant.InvariantProgram)
    (source : policy_invariant.InvariantEvent) (hwf : TransitionWF source.transition)
    (schema : policy_map.MapSchema) (accesses : Slice policy_map.MapAccess)
    (predicate : Expression) (B : Nat) : opt.Opt Expression → Prop
  | .None => True
  | .Some output => AggregateResult program source hwf schema accesses predicate B (.Some output) ∧
      ∀ (original : SemArb.World.PolicyMap.State (List ℚ) Nat) (env : Std.Usize → ℚ)
        (owned : Finset (List ℚ)), LookupCorrespondence original accesses.val env →
        (Finset.range accesses.val.length).image (nativeKeyAt accesses.val env) ⊆ owned →
        (∀ key ∈ owned, key ∉ (Finset.range accesses.val.length).image (nativeKeyAt accesses.val env) →
          cellContribution schema predicate (nativeEnvironment program.dimension source hwf env) key
              (SemArb.World.PolicyMap.next original (nativeUpdates accesses.val env) key) =
            cellContribution schema predicate (dimensionEnvironment program.dimension env) key (original key)) →
        expressionValue output env =
          (∑ key ∈ owned, cellContribution schema predicate (nativeEnvironment program.dimension source hwf env)
            key (SemArb.World.PolicyMap.next original (nativeUpdates accesses.val env) key)) -
          ∑ key ∈ owned, cellContribution schema predicate (dimensionEnvironment program.dimension env) key (original key)

theorem map_aggregate_change_native_spec (program : policy_invariant.InvariantProgram) (event : Std.Usize)
    (hevent : event.val < program.events.val.length)
    (hwf : TransitionWF (program.events.val[event.val]'hevent).transition)
    (schema : policy_map.MapSchema) (accesses : Slice policy_map.MapAccess)
    (predicate : Expression) (B : Nat) (hpredicate : ScalarExprWF predicate)
    (haccesses : ∀ access ∈ accesses.val, AccessRepresentation access)
    (hdimension : program.dimension.val < Usize.max) (hlen : accesses.val.length < Usize.max)
    (hlayout : (mapLayout program.state.val schema accesses.val).length < Usize.max)
    (hupdated : (program.events.val[event.val]'hevent).updated.val.length < Usize.max)
    (hpaths : ∀ path ∈ (program.events.val[event.val]'hevent).transition.coordinates.val,
      path.postings.val.length < Usize.max) :
    policy_map.map_aggregate_change program event schema accesses predicate ⦃ result =>
      FullAggregateResult program (program.events.val[event.val]'hevent) hwf schema accesses predicate B result ⦄ := by
  refine spec_mono (map_aggregate_change_spec program event hevent hwf schema accesses predicate B hpredicate
    haccesses hdimension hlen hlayout hupdated hpaths) ?_
  intro result established
  cases result with
  | None => trivial
  | Some output =>
    refine ⟨established, ?_⟩
    intro original env owned hlookup included frame
    obtain ⟨coordinates, hcoordinates⟩ := established.1
    obtain ⟨hw, hvalue⟩ := established.2.1
    simp only [expressionValue, dite_eq_left hw, hvalue env]
    rw [aggregate_prefix_native program.dimension _ hwf schema accesses.val predicate original env
      hcoordinates.access_shapes hlookup]
    symm
    exact SemArb.World.PolicyMap.aggregate_change owned
      ((Finset.range accesses.val.length).image (nativeKeyAt accesses.val env)) included _ _ frame

end SemArb.Realization.PolicyMapAggregate
