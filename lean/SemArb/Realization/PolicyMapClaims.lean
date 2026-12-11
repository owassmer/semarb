import SemArb.Realization.PolicyMapCoordinates
import SemArb.Realization.PolicyMapSubstitution
import SemArb.Realization.PolicyProgram

/-! Source support is lifted to the complete map layout without changing its meaning.
The extra coordinates have no source bounds, and source facts do not depend on the
arbitrary cell template. Instantiated map predicates remain induction premises. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace SemArb.Realization.PolicyMapClaims

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.PolicyOperator
open SemArb.Realization.PolicyInvariant SemArb.Realization.PolicyExpression
open SemArb.Realization.PolicyEvent SemArb.Realization.PolicyState
open SemArb.Realization.PolicyMapCoordinates SemArb.Realization.PolicyMapSubstitution
open SemArb.Realization.PolicyProgram SemArb.Realization.PolicyInvariantProgram
open scoped BigOperators

def templateCoordinates (program : policy_invariant.InvariantProgram) (schema : policy_map.MapSchema) :
    List Std.Usize := program.state.val ++ schema.key.val ++ schema.values.val

def TemplateEstablished (program : policy_invariant.InvariantProgram) (schema : policy_map.MapSchema)
    (expression : Expression) : Prop :=
  (∃ coordinates, CoordinatesEstablished program.dimension (alloc.vec.Vec.deref program.state)
    schema (Std.Array.empty policy_map.MapAccess).to_slice coordinates) ∧
    StateExpression (templateCoordinates program schema) expression

theorem map_template_valid_spec (program : policy_invariant.InvariantProgram) (schema : policy_map.MapSchema)
    (expression : Expression)
    (hcapacity : (templateCoordinates program schema).length < Usize.max) :
    policy_map.map_template_valid program schema expression
      ⦃ result => result = true → TemplateEstablished program schema expression ⦄ := by
  have hlength : program.state.val.length + schema.key.val.length + schema.values.val.length < Usize.max := by
    simpa only [templateCoordinates, List.length_append] using hcapacity
  unfold policy_map.map_template_valid
  rw [vector_clone_eq core.clone.CloneUsize program.state (fun _ _ => rfl), ok_bind]
  apply WP.spec_bind (append_indices_spec program.state (alloc.vec.Vec.deref schema.key) (by
    simp only [alloc.vec.Vec.deref, Slice.from_val]
    omega))
  intro prefixState hpartial
  apply WP.spec_bind (append_indices_spec prefixState (alloc.vec.Vec.deref schema.values) (by
    simp only [hpartial, List.length_append, alloc.vec.Vec.deref, Slice.from_val]
    omega))
  intro state hstate
  have hstate' : state.val = templateCoordinates program schema := by
    simp only [hstate, hpartial, alloc.vec.Vec.deref, Slice.from_val, templateCoordinates]
  simp only [lift, ok_bind]
  apply WP.spec_bind (map_coordinates_spec program.dimension (alloc.vec.Vec.deref program.state)
    schema (Std.Array.empty policy_map.MapAccess).to_slice (by simp [Std.Array.to_slice, Std.Array.empty]; omega) (by
      simpa [mapLayout, lookupCoordinates, alloc.vec.Vec.deref, templateCoordinates,
        Std.Array.to_slice, Std.Array.empty] using hcapacity))
  intro coordinates hcoordinates
  cases coordinates with
  | None => simp
  | Some coordinates =>
    simp only [ok_bind, ↓reduceIte]
    apply spec_mono (state_expression_spec expression (alloc.vec.Vec.deref state)
      (by simpa only [alloc.vec.Vec.deref, Slice.from_val, hstate'] using hcapacity))
    intro result hresult hv
    refine ⟨⟨coordinates, hcoordinates⟩, ?_⟩
    simpa only [alloc.vec.Vec.deref, Slice.from_val, hstate'] using hresult.mp hv

theorem map_predicates_valid_spec (program : policy_invariant.InvariantProgram) (schema : policy_map.MapSchema)
    (predicates : Slice Expression) (hlen : predicates.val.length < Usize.max)
    (hcapacity : (templateCoordinates program schema).length < Usize.max) :
    policy_map.map_predicates_valid program schema predicates ⦃ result => result = true →
      ∀ predicate ∈ predicates.val, TemplateEstablished program schema predicate ⦄ := by
  unfold policy_map.map_predicates_valid policy_map.map_predicates_valid_loop
  apply loop.spec_decr_nat
    (measure := fun s : Std.Usize × Bool => predicates.val.length - s.1.val)
    (inv := fun s : Std.Usize × Bool => s.1.val ≤ predicates.val.length ∧
      (s.2 = true → SourcePrefix (TemplateEstablished program schema) predicates.val s.1.val))
  · rintro ⟨index, valid⟩ ⟨hile, hbefore⟩
    dsimp only at *
    unfold policy_map.map_predicates_valid_loop.body
    by_cases hlt : index < Slice.len predicates
    · rw [ite_eq_left hlt]
      have hi : index.val < predicates.val.length := by simpa [Slice.len] using hlt
      cases valid with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        rw [eq_ok_of_spec_eq (Slice.index_usize_spec predicates index (by simpa [Slice.length] using hi)), ok_bind]
        apply WP.spec_bind (map_template_valid_spec program schema (predicates.val[index.val]'hi) hcapacity)
        intro nextValid hnextValid
        apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
        intro index1 hindex1
        have hindex1v : index1.val = index.val + 1 := by simpa using hindex1
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro hv
        rw [hindex1v, source_prefix_succ _ _ _ hi]
        exact ⟨hbefore rfl, hnextValid hv⟩
    · rw [ite_eq_right hlt, spec_ok]
      have hend : index.val = predicates.val.length := by
        have : ¬index.val < predicates.val.length := by simpa [Slice.len] using hlt
        omega
      intro hv
      exact (source_prefix_all _ _).mp (by simpa only [hend] using hbefore hv)
  · simp [SourcePrefix]

def ConstraintIndependent (templates : List Std.Usize) (constraint : policy_invariant.StateConstraint) : Prop :=
  ∀ coordinate ∈ templates, CoordinateFree coordinate constraint.remainder

theorem constraint_independent_loop_spec (constraints : alloc.vec.Vec policy_invariant.StateConstraint)
    (valid : Bool) (templates : alloc.vec.Vec Std.Usize)
    (hlen : constraints.val.length < Usize.max) (htemplates : templates.val.length < Usize.max) :
    policy_map.claim_state_loop1 constraints 0#usize valid templates
      ⦃ result => result = true → valid = true ∧
        ∀ constraint ∈ constraints.val, ConstraintIndependent templates.val constraint ⦄ := by
  unfold policy_map.claim_state_loop1
  apply loop.spec_decr_nat
    (measure := fun s : Std.Usize × Bool => constraints.val.length - s.1.val)
    (inv := fun s : Std.Usize × Bool => s.1.val ≤ constraints.val.length ∧
      (s.2 = true → valid = true ∧ SourcePrefix (ConstraintIndependent templates.val)
        constraints.val s.1.val))
  · rintro ⟨index, current⟩ ⟨hile, hbefore⟩
    dsimp only at *
    unfold policy_map.claim_state_loop1.body
    by_cases hlt : index < alloc.vec.Vec.len constraints
    · rw [ite_eq_left hlt]
      have hi : index.val < constraints.val.length := by simpa [alloc.vec.Vec.len] using hlt
      cases current with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        rw [alloc.vec.Vec.index_slice_index,
          eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec constraints index hi), ok_bind]
        apply WP.spec_bind (independent_spec (constraints.val[index.val]'hi).remainder
          (alloc.vec.Vec.deref templates) (by simpa [alloc.vec.Vec.deref] using htemplates))
        intro nextValid hnextValid
        apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
        intro index1 hindex1
        have hindex1v : index1.val = index.val + 1 := by simpa using hindex1
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro hv
        refine ⟨(hbefore rfl).1, ?_⟩
        rw [hindex1v, source_prefix_succ _ _ _ hi]
        refine ⟨(hbefore rfl).2, ?_⟩
        simpa only [ConstraintIndependent, alloc.vec.Vec.deref, Slice.from_val] using hnextValid.mp hv
    · rw [ite_eq_right hlt, spec_ok]
      have hend : index.val = constraints.val.length := by
        have : ¬index.val < constraints.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      intro hv
      refine ⟨(hbefore hv).1, ?_⟩
      exact (source_prefix_all _ _).mp (by simpa only [hend] using (hbefore hv).2)
  · simp [SourcePrefix]

theorem constraint_independent_loop2_spec (constraints : alloc.vec.Vec policy_invariant.StateConstraint)
    (valid : Bool) (templates : alloc.vec.Vec Std.Usize)
    (hlen : constraints.val.length < Usize.max) (htemplates : templates.val.length < Usize.max) :
    policy_map.claim_state_loop2 constraints 0#usize valid templates
      ⦃ result => result = true → valid = true ∧
        ∀ constraint ∈ constraints.val, ConstraintIndependent templates.val constraint ⦄ := by
  have heq : policy_map.claim_state_loop2 constraints 0#usize valid templates =
      policy_map.claim_state_loop1 constraints 0#usize valid templates := rfl
  rw [heq]
  exact constraint_independent_loop_spec constraints valid templates hlen htemplates

def NoExtraBounds (bounds : List Bound) (state : List Std.Usize) (start count : Nat) : Prop :=
  ∀ (index : Nat) (hi : index < state.length), start ≤ index → index < count →
    bounds.getD (state[index]'hi).val .None = .None

theorem no_extra_bounds_loop_spec (bounds : alloc.vec.Vec Bound) (state : alloc.vec.Vec Std.Usize)
    (start : Std.Usize) (hstart : start.val ≤ state.val.length)
    (hlen : state.val.length < Usize.max)
    (hbounded : ∀ coordinate ∈ state.val, coordinate.val < bounds.val.length) :
    policy_map.claim_state_loop0 bounds state start true
      ⦃ result => result = true → NoExtraBounds bounds.val state.val start.val state.val.length ⦄ := by
  unfold policy_map.claim_state_loop0
  apply loop.spec_decr_nat
    (measure := fun s : Std.Usize × Bool => state.val.length - s.1.val)
    (inv := fun s : Std.Usize × Bool => s.1.val ≤ state.val.length ∧ start.val ≤ s.1.val ∧
      (s.2 = true → NoExtraBounds bounds.val state.val start.val s.1.val))
  · rintro ⟨index, valid⟩ ⟨hile, hstartle, hbefore⟩
    dsimp only at *
    unfold policy_map.claim_state_loop0.body
    by_cases hlt : index < alloc.vec.Vec.len state
    · rw [ite_eq_left hlt]
      have hi : index.val < state.val.length := by simpa [alloc.vec.Vec.len] using hlt
      cases valid with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        rw [alloc.vec.Vec.index_slice_index,
          eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec state index hi), ok_bind,
          alloc.vec.Vec.index_slice_index,
          eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec bounds (state.val[index.val]'hi)
            (hbounded _ (List.getElem_mem hi))), ok_bind]
        have hlocal : (match bounds.val[(state.val[index.val]'hi).val]'(hbounded _ (List.getElem_mem hi)) with
            | .None => ok true
            | .Some _ => ok false) ⦃ result => result = true →
              bounds.val.getD (state.val[index.val]'hi).val .None = .None ⦄ := by
          rw [List.getD_eq_getElem _ _ (hbounded _ (List.getElem_mem hi))]
          cases hbound : bounds.val[(state.val[index.val]'hi).val]'(hbounded _ (List.getElem_mem hi)) <;> simp
        apply WP.spec_bind hlocal
        intro nextValid hnextValid
        apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
        intro index1 hindex1
        have hindex1v : index1.val = index.val + 1 := by simpa using hindex1
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
        intro hv j hj hjs hjn
        by_cases heq : j = index.val
        · subst j
          exact hnextValid hv
        · exact hbefore rfl j hj hjs (by omega)
    · rw [ite_eq_right hlt, spec_ok]
      have hend : index.val = state.val.length := by
        have : ¬index.val < state.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      simpa only [hend] using hbefore
  · refine ⟨hstart, le_refl _, ?_⟩
    dsimp only [NoExtraBounds]
    intro _ i _ hstart hi
    omega

structure ClaimStateEstablished (program : policy_invariant.InvariantProgram) (schema : policy_map.MapSchema)
    (accesses : Slice policy_map.MapAccess) (state : alloc.vec.Vec Std.Usize) : Prop where
  coordinates : CoordinatesEstablished program.dimension (alloc.vec.Vec.deref program.state) schema accesses state
  bound_dimension : program.bounds.val.length = program.dimension.val
  unrestricted : NoExtraBounds program.bounds.val state.val program.state.val.length state.val.length
  initial_free : ∀ constraint ∈ program.initial.val,
    ConstraintIndependent (schema.key.val ++ schema.values.val) constraint
  premises_free : ∀ constraint ∈ program.premises.val,
    ConstraintIndependent (schema.key.val ++ schema.values.val) constraint

def ClaimStateResult (program : policy_invariant.InvariantProgram) (schema : policy_map.MapSchema)
    (accesses : Slice policy_map.MapAccess) : opt.Opt (alloc.vec.Vec Std.Usize) → Prop
  | .None => True
  | .Some state => ClaimStateEstablished program schema accesses state

theorem claim_state_spec (program : policy_invariant.InvariantProgram) (schema : policy_map.MapSchema)
    (accesses : Slice policy_map.MapAccess) (hlen : accesses.val.length < Usize.max)
    (hcapacity : (mapLayout program.state.val schema accesses.val).length < Usize.max)
    (hinitial : program.initial.val.length < Usize.max)
    (hpremises : program.premises.val.length < Usize.max) :
    policy_map.claim_state program schema accesses ⦃ ClaimStateResult program schema accesses ⦄ := by
  unfold policy_map.claim_state
  by_cases hbad : alloc.vec.Vec.len program.bounds != program.dimension
  · simp [hbad, ClaimStateResult]
  · rw [ite_eq_right hbad]
    have hdimension : program.bounds.val.length = program.dimension.val := by
      simpa [alloc.vec.Vec.len] using hbad
    apply WP.spec_bind (map_coordinates_spec program.dimension (alloc.vec.Vec.deref program.state)
      schema accesses hlen (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hcapacity))
    intro result hresult
    cases result with
    | None => simp [ClaimStateResult]
    | Some state =>
      have hlayout : state.val = mapLayout program.state.val schema accesses.val := by
        simpa only [alloc.vec.Vec.deref, Slice.from_val] using hresult.layout
      have hlength : state.val.length = program.state.val.length + schema.key.val.length +
          schema.values.val.length + (lookupCoordinates accesses.val).length := by
        simp only [hlayout, mapLayout, List.length_append]
      have hslen : state.val.length < Usize.max := by simpa only [hlayout] using hcapacity
      dsimp only
      apply WP.spec_bind (no_extra_bounds_loop_spec program.bounds state (alloc.vec.Vec.len program.state)
        (by simpa [alloc.vec.Vec.len] using (show program.state.val.length ≤ state.val.length by omega))
        hslen (by
          intro coordinate hmem
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
          have hp := (hresult.state_valid i hi).1
          simp only [alloc.vec.Vec.deref, Slice.from_val, List.getD_eq_getElem _ _ hi] at hp
          change (state.val[i]'hi).val < program.dimension.val at hp
          simpa only [hdimension] using hp))
      intro valid hvalid
      rw [vector_clone_eq core.clone.CloneUsize schema.key (fun _ _ => rfl), ok_bind]
      apply WP.spec_bind (append_indices_spec schema.key (alloc.vec.Vec.deref schema.values) (by
        simp only [alloc.vec.Vec.deref, Slice.from_val]
        omega))
      intro templates htemplates
      have htemplates' : templates.val = schema.key.val ++ schema.values.val := by
        simpa only [alloc.vec.Vec.deref, Slice.from_val] using htemplates
      have htlen : templates.val.length < Usize.max := by
        simp only [htemplates', List.length_append]
        omega
      apply WP.spec_bind (constraint_independent_loop_spec program.initial valid templates hinitial htlen)
      intro initialValid hinitialValid
      apply WP.spec_bind (constraint_independent_loop2_spec program.premises initialValid templates hpremises htlen)
      intro premisesValid hpremisesValid
      cases premisesValid with
      | false => simp [ClaimStateResult]
      | true =>
        simp only [↓reduceIte, spec_ok, ClaimStateResult]
        have hi := hinitialValid (hpremisesValid rfl).1
        exact ⟨hresult, hdimension, by simpa [alloc.vec.Vec.len] using hvalid hi.1,
          by simpa only [htemplates'] using hi.2,
          by simpa only [htemplates'] using (hpremisesValid rfl).2⟩

theorem zero_padding_spec (new : Std.Usize) (original : alloc.vec.Vec num.Q)
    (hshape : original.val.length ≤ new.val) (hcapacity : new.val < Usize.max) :
    policy_map.lift_constraints_loop0_loop0 new original ⦃ output =>
      output.val = original.val ++ List.replicate (new.val - original.val.length) num.Q.Zero ⦄ := by
  unfold policy_map.lift_constraints_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun current : alloc.vec.Vec num.Q => new.val - current.val.length)
    (inv := fun current : alloc.vec.Vec num.Q => original.val.length ≤ current.val.length ∧
      current.val.length ≤ new.val ∧ current.val = original.val ++
        List.replicate (current.val.length - original.val.length) num.Q.Zero)
  · intro current ⟨hbefore, hle, hcurrent⟩
    unfold policy_map.lift_constraints_loop0_loop0.body
    by_cases hlt : alloc.vec.Vec.len current < new
    · rw [ite_eq_left hlt, num.Q.zero, ok_bind]
      have hi : current.val.length < new.val := by simpa [alloc.vec.Vec.len] using hlt
      apply WP.spec_bind (alloc.vec.Vec.push_spec current num.Q.Zero (by omega))
      intro next hnext
      have hlength : next.val.length = current.val.length + 1 := by simp [hnext]
      have hdifference : next.val.length - original.val.length =
          (current.val.length - original.val.length) + 1 := by omega
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
      calc
        next.val = current.val ++ [num.Q.Zero] := hnext
        _ = (original.val ++ List.replicate (current.val.length - original.val.length) num.Q.Zero) ++
            [num.Q.Zero] := congrArg (fun values : List num.Q => values ++ [num.Q.Zero]) hcurrent
        _ = original.val ++ List.replicate (next.val.length - original.val.length) num.Q.Zero := by
          rw [hdifference, List.replicate_succ', List.append_assoc]
    · rw [ite_eq_right hlt, spec_ok]
      have hend : current.val.length = new.val := by
        have : ¬current.val.length < new.val := by simpa [alloc.vec.Vec.len] using hlt
        omega
      simpa only [hend] using hcurrent
  · simp [hshape]

def LiftedConstraint (old new : Nat) (original lifted : policy_invariant.StateConstraint) : Prop :=
  original.coefficients.val.length = old ∧
    lifted.coefficients.val = original.coefficients.val ++ List.replicate (new - old) num.Q.Zero ∧
    lifted.remainder = original.remainder

def LiftConstraintsResult (old new : Std.Usize) (constraints : Slice policy_invariant.StateConstraint) :
    opt.Opt (alloc.vec.Vec policy_invariant.StateConstraint) → Prop
  | .None => True
  | .Some output => old.val ≤ new.val ∧
      List.Forall₂ (LiftedConstraint old.val new.val) constraints.val output.val

theorem lift_constraints_spec (old new : Std.Usize) (constraints : Slice policy_invariant.StateConstraint)
    (hcapacity : new.val < Usize.max) (hlen : constraints.val.length < Usize.max) :
    policy_map.lift_constraints old new constraints ⦃ LiftConstraintsResult old new constraints ⦄ := by
  unfold policy_map.lift_constraints
  by_cases hbad : old > new
  · simp [hbad, LiftConstraintsResult]
  · rw [ite_eq_right hbad]
    have horder : old.val ≤ new.val := by
      have : ¬old.val > new.val := hbad
      omega
    have hloop : policy_map.lift_constraints_loop0 old new constraints
        (alloc.vec.Vec.new policy_invariant.StateConstraint) 0#usize true ⦃ result => result.2 = true →
          List.Forall₂ (LiftedConstraint old.val new.val) constraints.val result.1.val ⦄ := by
      unfold policy_map.lift_constraints_loop0
      apply loop.spec_decr_nat
        (measure := fun s : alloc.vec.Vec policy_invariant.StateConstraint × Std.Usize × Bool =>
          constraints.val.length - s.2.1.val)
        (inv := fun s : alloc.vec.Vec policy_invariant.StateConstraint × Std.Usize × Bool =>
          s.2.1.val ≤ constraints.val.length ∧ (s.2.2 = true →
            List.Forall₂ (LiftedConstraint old.val new.val) (constraints.val.take s.2.1.val) s.1.val))
      · rintro ⟨output, index, valid⟩ ⟨hile, hbefore⟩
        dsimp only at *
        unfold policy_map.lift_constraints_loop0.body
        by_cases hlt : index < Slice.len constraints
        · rw [ite_eq_left hlt]
          have hi : index.val < constraints.val.length := by simpa [Slice.len] using hlt
          cases valid with
          | false => simp
          | true =>
            simp only [↓reduceIte]
            rw [eq_ok_of_spec_eq (Slice.index_usize_spec constraints index (by simpa [Slice.length] using hi)), ok_bind]
            by_cases hwrong : alloc.vec.Vec.len (constraints.val[index.val]'hi).coefficients != old
            · rw [ite_eq_left hwrong]
              apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
              intro index1 hindex1
              have hv : index1.val = index.val + 1 := by simpa using hindex1
              rw [spec_ok]
              dsimp only
              exact ⟨⟨by omega, by simp⟩, by omega⟩
            · rw [ite_eq_right hwrong]
              have hsource : (constraints.val[index.val]'hi).coefficients.val.length = old.val := by
                simpa [alloc.vec.Vec.len] using hwrong
              rw [vector_clone_eq num.Q.Insts.CoreCloneClone
                (constraints.val[index.val]'hi).coefficients (fun q _ => q_clone_eq q), ok_bind]
              apply WP.spec_bind (zero_padding_spec new (constraints.val[index.val]'hi).coefficients
                (by omega) hcapacity)
              intro coefficients hcoefficients
              simp only [expression_clone_eq, ok_bind]
              have houtputlen : output.val.length = index.val := by
                have hlenEq := (hbefore rfl).length_eq
                simp only [List.length_take] at hlenEq
                omega
              apply WP.spec_bind (alloc.vec.Vec.push_spec output
                ⟨coefficients, (constraints.val[index.val]'hi).remainder⟩ (by omega))
              intro next hnext
              apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
              intro index1 hindex1
              have hv : index1.val = index.val + 1 := by simpa using hindex1
              rw [spec_ok]
              dsimp only
              refine ⟨⟨by omega, ?_⟩, by omega⟩
              intro _
              rw [hv, List.take_succ_eq_append_getElem hi, hnext]
              apply List.rel_append (hbefore rfl)
              apply List.Forall₂.cons
              · exact ⟨hsource, by simpa only [hsource] using hcoefficients, rfl⟩
              · exact List.Forall₂.nil
        · rw [ite_eq_right hlt, spec_ok]
          have hend : index.val = constraints.val.length := by
            have : ¬index.val < constraints.val.length := by simpa [Slice.len] using hlt
            omega
          simpa only [hend, List.take_length] using hbefore
      · simp
    apply WP.spec_bind hloop
    rintro ⟨output, valid⟩ houtput
    cases valid with
    | false => simp [LiftConstraintsResult]
    | true =>
      change ok (.Some output) ⦃ LiftConstraintsResult old new constraints ⦄
      rw [spec_ok]
      exact ⟨horder, houtput rfl⟩

theorem lifted_constraint_value (globals extra : List Std.Usize)
    (original lifted : policy_invariant.StateConstraint)
    (h : LiftedConstraint globals.length (globals ++ extra).length original lifted)
    (env : Std.Usize → ℚ) :
    constraintValue (globals ++ extra) lifted env = constraintValue globals original env := by
  have hzero : ∀ j, globals.length ≤ j → coefficientAt lifted j = 0 := by
    intro j hj
    unfold coefficientAt
    rw [h.2.1, List.getD_append_right _ _ _ _ (by rw [h.1]; exact hj)]
    simp [absQ]
  have hbefore : ∀ j, j < globals.length → coefficientAt lifted j = coefficientAt original j := by
    intro j hj
    unfold coefficientAt
    rw [h.2.1, List.getD_append _ _ _ _ (by rw [h.1]; exact hj)]
  unfold constraintValue
  rw [h.2.2]
  congr 1
  unfold linearPrefix
  have hsubset : Finset.range globals.length ⊆ Finset.range (globals ++ extra).length :=
    Finset.range_mono (by simp)
  calc
    (∑ j ∈ Finset.range (globals ++ extra).length,
      coefficientAt lifted j * env ((globals ++ extra).getD j 0#usize)) =
        ∑ j ∈ Finset.range globals.length,
          coefficientAt lifted j * env ((globals ++ extra).getD j 0#usize) := by
      symm
      apply Finset.sum_subset hsubset
      intro j _ houtside
      have hj : globals.length ≤ j := by simp only [Finset.mem_range] at houtside; omega
      rw [hzero j hj, zero_mul]
    _ = ∑ j ∈ Finset.range globals.length, coefficientAt original j * env (globals.getD j 0#usize) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hji := Finset.mem_range.mp hj
      rw [hbefore j hji, List.getD_append _ _ _ _ hji]

theorem constraints_hold_cons (state : List Std.Usize) (head : policy_invariant.StateConstraint)
    (tail : List policy_invariant.StateConstraint) (env : Std.Usize → ℚ) :
    ConstraintsHold state (head :: tail) env ↔
      0 ≤ constraintValue state head env ∧ ConstraintsHold state tail env := by
  simp only [ConstraintsHold, List.mem_cons, forall_eq_or_imp]

theorem lifted_constraints_hold_iff (globals extra : List Std.Usize)
    (original lifted : List policy_invariant.StateConstraint)
    (h : List.Forall₂ (LiftedConstraint globals.length (globals ++ extra).length) original lifted)
    (env : Std.Usize → ℚ) :
    ConstraintsHold (globals ++ extra) lifted env ↔ ConstraintsHold globals original env := by
  induction h with
  | nil => simp [ConstraintsHold]
  | @cons original lifted originals lifteds hhead _ ih =>
    rw [constraints_hold_cons, constraints_hold_cons,
      lifted_constraint_value globals extra original lifted hhead env, ih]

def AppendedPredicates (state : List Std.Usize) (original : List policy_invariant.StateConstraint)
    (expressions : List Expression) (output : alloc.vec.Vec policy_invariant.StateConstraint) : Prop :=
  output.val.length = original.length + expressions.length ∧
    ∀ env, ConstraintsHold state output.val env ↔
      ConstraintsHold state original env ∧ ∀ expression ∈ expressions, 0 ≤ expressionValue expression env

theorem append_predicates_spec (state : Slice Std.Usize)
    (original : alloc.vec.Vec policy_invariant.StateConstraint) (expressions : Slice Expression)
    (hstate : state.val.length < Usize.max)
    (hcapacity : original.val.length + expressions.val.length < Usize.max)
    (hwf : InputsWF expressions.val)
    (hform : ∀ expression ∈ expressions.val, 2 * (formLimbCap expression + 1) + 4 < Usize.max) :
    policy_map.append_predicates state original expressions
      ⦃ AppendedPredicates state.val original.val expressions.val ⦄ := by
  unfold policy_map.append_predicates policy_map.append_predicates_loop
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec policy_invariant.StateConstraint × Std.Usize =>
      expressions.val.length - s.2.val)
    (inv := fun s : alloc.vec.Vec policy_invariant.StateConstraint × Std.Usize =>
      s.2.val ≤ expressions.val.length ∧
      AppendedPredicates state.val original.val (expressions.val.take s.2.val) s.1)
  · rintro ⟨output, index⟩ ⟨hile, hlength, hbefore⟩
    dsimp only at *
    unfold policy_map.append_predicates_loop.body
    by_cases hlt : index < Slice.len expressions
    · rw [ite_eq_left hlt]
      have hi : index.val < expressions.val.length := by simpa [Slice.len] using hlt
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec expressions index (by simpa [Slice.length] using hi)), ok_bind]
      apply WP.spec_bind (state_form_spec state (expressions.val[index.val]'hi)
        (hwf _ (List.getElem_mem hi)) hstate (hform _ (List.getElem_mem hi)))
      intro form hform
      apply WP.spec_bind (alloc.vec.Vec.push_spec output form (by
        simp only [List.length_take] at hlength
        omega))
      intro next hnext
      apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
      intro index1 hindex1
      have hv : index1.val = index.val + 1 := by simpa using hindex1
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
      · simp only [hnext, List.length_append, List.length_cons, List.length_nil,
          hv, List.length_take] at *
        omega
      · intro env
        simp only [hnext, constraints_hold_append, hv, List.take_succ_eq_append_getElem hi]
        rw [hbefore env]
        have hlast : ConstraintsHold state.val [form] env ↔
            0 ≤ expressionValue (expressions.val[index.val]'hi) env := by
          simp only [ConstraintsHold, List.mem_singleton, forall_eq, hform.2.2 env]
        rw [hlast]
        simp only [List.mem_append, or_imp, forall_and, List.mem_singleton, forall_eq, and_assoc]
    · rw [ite_eq_right hlt, spec_ok]
      have hend : index.val = expressions.val.length := by
        have : ¬index.val < expressions.val.length := by simpa [Slice.len] using hlt
        omega
      exact ⟨by simpa only [hend, List.take_length] using hlength,
        by simpa only [hend, List.take_length] using hbefore⟩
  · simp [AppendedPredicates]

end SemArb.Realization.PolicyMapClaims
