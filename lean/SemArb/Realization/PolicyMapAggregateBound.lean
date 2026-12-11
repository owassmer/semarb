import SemArb.Realization.PolicyMapAggregate
import SemArb.Realization.PolicyMapPremises
import SemArb.Realization.PolicyMapSemantics
import SemArb.Realization.StructuralEquality

/-! An owned aggregate covers the original distinct lookup keys only when its
contribution is one of the universally certified native predicates. The checker
derives the inequality from the complete owned sum and its zero default rule. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000

namespace SemArb.Realization.PolicyMapAggregateBound

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.PolicyOperator
open SemArb.Realization.PolicyInvariant SemArb.Realization.PolicyMapSubstitution
open SemArb.Realization.PolicyMapCoordinates SemArb.Realization.PolicyMapSuccessor
open SemArb.Realization.PolicyMapClaims SemArb.Realization.PolicyMapPremises
open SemArb.Realization.PolicyMapAggregate SemArb.Realization.PolicyMapSemantics
open SemArb.Realization.PolicyMapInitial SemArb.Realization.PolicyEventUpdate
open SemArb.Realization.PolicySubstitution
open scoped BigOperators

attribute [local instance] Classical.propDecidable

private theorem bind_pair_spec {A B C : Type} {command : Result (A × B)}
    {next : A → B → Result C} {before : A × B → Prop} {after : C → Prop}
    (hcommand : command ⦃ before ⦄) (hnext : ∀ a b, before (a, b) → next a b ⦃ after ⦄) :
    (do let (a, b) ← command; next a b) ⦃ after ⦄ :=
  WP.spec_bind hcommand (fun ⟨a, b⟩ hab => hnext a b hab)

noncomputable def aggregateLookupAt (dimension : Std.Usize) (schema : policy_map.MapSchema)
    (accesses : List policy_map.MapAccess) (predicate : Expression) (index : Nat)
    (env : Std.Usize → ℚ) : ℚ :=
  if hi : index < accesses.length then
    if NewKeyPrefix accesses (accesses[index]'hi) index env then
      expressionValue predicate (lookupEnvironment dimension schema (accesses[index]'hi) env)
    else 0
  else 0

noncomputable def aggregateLookupPrefix (dimension : Std.Usize) (schema : policy_map.MapSchema)
    (accesses : List policy_map.MapAccess) (predicate : Expression) (count : Nat)
    (env : Std.Usize → ℚ) : ℚ :=
  ∑ index ∈ Finset.range count, aggregateLookupAt dimension schema accesses predicate index env

def aggregateLookupCostAt (B : Nat) (accesses : List policy_map.MapAccess)
    (predicate : Expression) (index : Nat) : Nat :=
  if hi : index < accesses.length then
    firstKeyCost B accesses (accesses[index]'hi) index +
      lookupPredicateCost B (accesses[index]'hi) predicate + 2
  else 0

def aggregateLookupCost (B : Nat) (accesses : List policy_map.MapAccess)
    (predicate : Expression) (count : Nat) : Nat :=
  1 + ∑ index ∈ Finset.range count, aggregateLookupCostAt B accesses predicate index

theorem aggregate_predicate_membership_spec (predicate : Expression) (predicates : Slice Expression)
    (length : predicates.val.length < Usize.max) :
    policy_map.map_aggregate_bound_loop0 predicate predicates 0#usize false ⦃ found =>
      found = true ↔ predicate ∈ predicates.val ⦄ := by
  unfold policy_map.map_aggregate_bound_loop0
  apply loop.spec_decr_nat
    (measure := fun s : Std.Usize × Bool => predicates.val.length - s.1.val)
    (inv := fun s => s.1.val ≤ predicates.val.length ∧
      (s.2 = true ↔ predicate ∈ predicates.val.take s.1.val))
  · rintro ⟨index, found⟩ ⟨through, previous⟩
    dsimp only at *
    unfold policy_map.map_aggregate_bound_loop0.body
    by_cases inside : index < Slice.len predicates
    · rw [ite_eq_left inside]
      have hi : index.val < predicates.val.length := by simpa [Slice.len] using inside
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec predicates index hi)]
      simp only [ok_bind]
      apply WP.spec_bind (StructuralEquality.scalar_expr_eq_spec (predicates.val[index.val]'hi) predicate)
      intro equal hequal
      apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
      intro next hnext
      have hn : next.val = index.val + 1 := by simpa using hnext
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [hn, List.take_succ_eq_append_getElem hi]
      simp only [Bool.or_eq_true, previous, hequal, List.mem_append, List.mem_singleton]
      tauto
    · rw [ite_eq_right inside, spec_ok]
      have finished : index.val = predicates.val.length := by
        have : ¬index.val < predicates.val.length := by simpa [Slice.len] using inside
        omega
      simpa only [finished, List.take_length] using previous
  · simp

theorem aggregate_lookup_sum_spec (program : policy_invariant.InvariantProgram)
    (schema : policy_map.MapSchema) (accesses : Slice policy_map.MapAccess) (predicate : Expression)
    (B : Nat) (zero : num.Q) (zeroValue : absQ zero = 0) (zeroWF : QWF zero) (zeroSize : qLimbs zero = 0)
    (predicateWF : ScalarExprWF predicate)
    (keys : ∀ access ∈ accesses.val, InputsWF access.key.val)
    (shapes : ∀ access ∈ accesses.val, AccessShape schema.key schema.values access)
    (dimension : program.dimension.val < Usize.max) (length : accesses.val.length < Usize.max)
    (capacity : (templateCoordinates program schema).length < Usize.max) :
    policy_map.map_aggregate_bound_loop1 program.dimension program.state program.initial program.bounds
      program.premises program.events program.wealth schema accesses predicate (.Const zero) 0#usize true
      ⦃ result => result.2 = true →
        Represents result.1 (aggregateLookupPrefix program.dimension schema accesses.val predicate accesses.val.length) ∧
        expressionCost B result.1 ≤ aggregateLookupCost B accesses.val predicate accesses.val.length ⦄ := by
  have keyLength : schema.key.val.length < Usize.max := by
    simp only [templateCoordinates, List.length_append] at capacity
    omega
  unfold policy_map.map_aggregate_bound_loop1
  apply loop.spec_decr_nat
    (measure := fun s : Expression × Std.Usize × Bool => accesses.val.length - s.2.1.val)
    (inv := fun s => s.2.1.val ≤ accesses.val.length ∧ (s.2.2 = true →
      Represents s.1 (aggregateLookupPrefix program.dimension schema accesses.val predicate s.2.1.val) ∧
      expressionCost B s.1 ≤ aggregateLookupCost B accesses.val predicate s.2.1.val))
  · rintro ⟨current, index, valid⟩ ⟨through, previous⟩
    dsimp only at *
    unfold policy_map.map_aggregate_bound_loop1.body
    by_cases inside : index < Slice.len accesses
    · rw [ite_eq_left inside]
      have hi : index.val < accesses.val.length := by simpa [Slice.len] using inside
      cases valid with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        obtain ⟨currentRep, currentCost⟩ := previous rfl
        rw [eq_ok_of_spec_eq (Slice.index_usize_spec accesses index hi)]
        simp only [ok_bind]
        apply WP.spec_bind (map_lookup_predicate_spec program schema (accesses.val[index.val]'hi)
          predicate B predicateWF (keys _ (List.getElem_mem hi)) (shapes _ (List.getElem_mem hi)) dimension capacity)
        intro contribution hcontribution
        cases contribution with
        | None =>
          simp only [ok_bind]
          apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
          intro next hnext
          have hn : next.val = index.val + 1 := by simpa using hnext
          rw [spec_ok]
          dsimp only
          exact ⟨⟨by omega, by simp⟩, by omega⟩
        | Some contribution =>
          have hstep : (do
              let first ← policy_map.first_key accesses index
              match first with
              | .None => ok (current, false)
              | .Some first => do
                let term ← policy_map.multiply first contribution
                let total ← policy_operator.add_expression current term
                ok (total, true)) ⦃ result => result.2 = true →
                Represents result.1 (aggregateLookupPrefix program.dimension schema accesses.val predicate (index.val + 1)) ∧
                expressionCost B result.1 ≤ aggregateLookupCost B accesses.val predicate (index.val + 1) ⦄ := by
            apply WP.spec_bind (first_key_spec accesses index B hi
              (fun access member => ⟨keys access member,
                (shapes access member).1.trans (shapes _ (List.getElem_mem hi)).1.symm⟩)
              length (by rw [(shapes _ (List.getElem_mem hi)).1]; exact keyLength))
            intro first hfirst
            cases first with
            | None => exact False.elim hfirst
            | Some first =>
              simp only [multiply_eq, add_expression_eq, ok_bind, spec_ok]
              intro _
              refine ⟨represents_congr _ _ _ (represents_add _ _ _ _ currentRep
                (FeeExpression.represents_multiply _ _ _ _ hfirst.1 hcontribution.2.1)) ?_, ?_⟩
              · intro env
                simp only [aggregateLookupPrefix, Finset.sum_range_succ, aggregateLookupAt, dite_eq_left hi]
                by_cases fresh : NewKeyPrefix accesses.val (accesses.val[index.val]'hi) index.val env
                · simp only [fresh, ite_true, one_mul]
                · simp only [fresh, ite_false, zero_mul, add_zero]
              · have contributionCost := hcontribution.2.2
                have firstCost := hfirst.2
                simp only [expressionCost, aggregateLookupCost, Finset.sum_range_succ,
                  aggregateLookupCostAt, dite_eq_left hi] at *
                omega
          apply bind_pair_spec hstep
          intro total nextValid htotal
          apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
          intro next hnext
          have hn : next.val = index.val + 1 := by simpa using hnext
          rw [spec_ok]
          dsimp only
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          intro validNext
          simpa only [hn] using htotal validNext
    · rw [ite_eq_right inside, spec_ok]
      have finished : index.val = accesses.val.length := by
        have : ¬index.val < accesses.val.length := by simpa [Slice.len] using inside
        omega
      simpa only [finished] using previous
  · refine ⟨by simp, ?_⟩
    intro _
    refine ⟨represents_congr _ _ _ (FeeExpression.represents_constant zero zeroWF) ?_, ?_⟩
    · intro env
      simp [aggregateLookupPrefix, zeroValue]
    · simp [expressionCost, aggregateLookupCost, zeroSize]

def AggregateBoundResult (program : policy_invariant.InvariantProgram) (schema : policy_map.MapSchema)
    (accesses : Slice policy_map.MapAccess) (aggregate : policy_map.MapAggregate)
    (predicates : Slice Expression) (B : Nat) : opt.Opt Expression → Prop
  | .None => True
  | .Some output =>
      aggregate.coordinate ∈ program.state.val ∧ aggregate.contribution ∈ predicates.val ∧
      TemplateEstablished program schema aggregate.contribution ∧
      (∃ coordinates, CoordinatesEstablished program.dimension program.state.deref schema accesses coordinates) ∧
      Represents output (fun env => env aggregate.coordinate -
        aggregateLookupPrefix program.dimension schema accesses.val aggregate.contribution accesses.val.length env) ∧
      expressionCost B output ≤ aggregateLookupCost B accesses.val aggregate.contribution accesses.val.length + B + 3

theorem map_aggregate_bound_spec (program : policy_invariant.InvariantProgram)
    (schema : policy_map.MapSchema) (accesses : Slice policy_map.MapAccess)
    (aggregate : policy_map.MapAggregate) (predicates : Slice Expression) (B : Nat)
    (predicateWF : ScalarExprWF aggregate.contribution)
    (keys : ∀ access ∈ accesses.val, InputsWF access.key.val)
    (dimension : program.dimension.val < Usize.max) (length : accesses.val.length < Usize.max)
    (predicateLength : predicates.val.length < Usize.max)
    (layout : (mapLayout program.state.val schema accesses.val).length < Usize.max) :
    policy_map.map_aggregate_bound program schema accesses aggregate predicates
      ⦃ AggregateBoundResult program schema accesses aggregate predicates B ⦄ := by
  have capacity : (templateCoordinates program schema).length < Usize.max := by
    simp only [mapLayout, templateCoordinates, List.length_append] at *
    omega
  have stateLength : program.state.val.length < Usize.max := by
    simp only [templateCoordinates, List.length_append] at capacity
    omega
  unfold policy_map.map_aggregate_bound
  apply WP.spec_bind (contains_spec program.state.deref aggregate.coordinate
    (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using stateLength))
  intro member hmember
  cases member with
  | false => simp [AggregateBoundResult]
  | true =>
    simp only [↓reduceIte]
    apply WP.spec_bind (map_template_valid_spec program schema aggregate.contribution capacity)
    intro valid hvalid
    cases valid with
    | false => simp [AggregateBoundResult]
    | true =>
      simp only [↓reduceIte]
      apply WP.spec_bind (map_coordinates_spec program.dimension program.state.deref schema accesses length
        (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using layout))
      intro coordinates hcoordinates
      cases coordinates with
      | None => simp [AggregateBoundResult]
      | Some coordinates =>
        apply WP.spec_bind (aggregate_predicate_membership_spec aggregate.contribution predicates predicateLength)
        intro nonnegative hnonnegative
        cases nonnegative with
        | false => simp [AggregateBoundResult]
        | true =>
          simp only [↓reduceIte]
          apply WP.spec_bind q_zero_spec
          rintro zero ⟨zeroValue, zeroWF, zeroSize⟩
          simp only [constant_expression_eq, ok_bind]
          apply bind_pair_spec (aggregate_lookup_sum_spec program schema accesses aggregate.contribution B
            zero zeroValue zeroWF zeroSize predicateWF keys hcoordinates.access_shapes dimension length capacity)
          intro total complete htotal
          cases complete with
          | false => simp [AggregateBoundResult]
          | true =>
            obtain ⟨totalRep, totalCost⟩ := htotal rfl
            dsimp only at totalRep totalCost
            simp only [↓reduceIte, policy_map.input, subtract_expression_eq, ok_bind, spec_ok, AggregateBoundResult]
            refine ⟨by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hmember.mp rfl,
              hnonnegative.mp rfl, hvalid rfl, ⟨coordinates, hcoordinates⟩,
              represents_subtract _ _ _ _ ⟨trivial, fun _ => rfl⟩ totalRep, ?_⟩
            simp only [expressionCost]
            omega

theorem aggregate_lookup_native (dimension : Std.Usize) (schema : policy_map.MapSchema)
    (accesses : List policy_map.MapAccess) (predicate : Expression)
    (original : World.PolicyMap.State (List ℚ) Nat) (env : Std.Usize → ℚ)
    (shapes : ∀ access ∈ accesses, AccessShape schema.key schema.values access)
    (lookup : LookupCorrespondence original accesses env) :
    aggregateLookupPrefix dimension schema accesses predicate accesses.length env =
      ∑ key ∈ (Finset.range accesses.length).image (nativeKeyAt accesses env),
        cellContribution schema predicate (dimensionEnvironment dimension env) key (original key) := by
  rw [← sum_first_values (nativeKeyAt accesses env)
    (fun key => cellContribution schema predicate (dimensionEnvironment dimension env) key (original key)) accesses.length]
  unfold aggregateLookupPrefix
  apply Finset.sum_congr rfl
  intro index member
  have hi := Finset.mem_range.mp member
  simp only [aggregateLookupAt, dite_eq_left hi, ← new_key_is_first accesses index hi env]
  by_cases first : NewKeyPrefix accesses (accesses[index]'hi) index env
  · simp only [first, ite_true, nativeKeyAt, dite_eq_left hi]
    rw [lookup_environment_native dimension schema accesses (accesses[index]'hi) original env
      (List.getElem_mem hi) (shapes _ (List.getElem_mem hi)) lookup]
    rfl
  · simp [first]

/-- The bound is justified by the current owned native map and the certified zero
contribution outside that support. No source-event guard is assumed here. -/
theorem aggregate_bound_native_nonnegative (program : policy_invariant.InvariantProgram)
    (schema : policy_map.MapSchema) (accesses : Slice policy_map.MapAccess)
    (aggregate : policy_map.MapAggregate) (predicates : Slice Expression) (B : Nat) (output : Expression)
    (established : AggregateBoundResult program schema accesses aggregate predicates B (.Some output))
    (original : World.PolicyMap.State (List ℚ) Nat) (owned : Finset (List ℚ)) (env : Std.Usize → ℚ)
    (lookup : LookupCorrespondence original accesses.val env)
    (native : NativePredicates schema predicates.val (dimensionEnvironment program.dimension env) original)
    (ownedShapes : ∀ key ∈ owned, NativeKeyShape schema key)
    (prior : env aggregate.coordinate = ∑ key ∈ owned,
      cellContribution schema aggregate.contribution (dimensionEnvironment program.dimension env) key (original key))
    (defaultZero : ∀ key ∈ (Finset.range accesses.val.length).image (nativeKeyAt accesses.val env),
      key ∉ owned →
      cellContribution schema aggregate.contribution (dimensionEnvironment program.dimension env) key (original key) = 0) :
    0 ≤ expressionValue output env := by
  obtain ⟨_, predicateMember, _, ⟨coordinates, shape⟩, representation, _⟩ := established
  rw [represents_value _ _ representation env,
    aggregate_lookup_native program.dimension schema accesses.val aggregate.contribution original env shape.access_shapes lookup,
    prior]
  apply World.PolicyMap.aggregate_covers_new_keys owned _ _ ?_ defaultZero
  intro key member
  rcases Finset.mem_union.mp member with old | touched
  · exact native key (ownedShapes key old) aggregate.contribution predicateMember
  · obtain ⟨index, inside, rfl⟩ := Finset.mem_image.mp touched
    have hi := Finset.mem_range.mp inside
    apply native _ ?_ aggregate.contribution predicateMember
    simp only [NativeKeyShape, nativeKeyAt, dite_eq_left hi, keyValues, List.length_map]
    exact (shape.access_shapes _ (List.getElem_mem hi)).1

end SemArb.Realization.PolicyMapAggregateBound
