import SemArb.Realization.PolicyMapDeclarations
import SemArb.Realization.PolicyMapPremises

/-! The whole-program guard checks the original source expressions against every map
template. Event successors remain the actual simultaneous source posting transition. -/

set_option autoImplicit false
set_option maxHeartbeats 7000000

namespace SemArb.Realization.PolicyMapIndependence

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.PolicyOperator
open SemArb.Realization.PolicyInvariant SemArb.Realization.PolicyExpression
open SemArb.Realization.PolicyEvent SemArb.Realization.PolicyEventUpdate
open SemArb.Realization.PolicyMapInitial SemArb.Realization.PolicyMapClaims
open SemArb.Realization.PolicyMapCoordinates SemArb.Realization.PolicyMapCollections
open SemArb.Realization.PolicyMapPremises SemArb.Realization.PolicyMapDeclarations
open SemArb.Realization.PolicyMapSubstitution

theorem source_constraints_independent_spec (constraints : alloc.vec.Vec policy_invariant.StateConstraint)
    (templates : Slice Std.Usize) (initial : Bool)
    (hcount : constraints.val.length < Usize.max) (htemplates : templates.val.length < Usize.max) :
    policy_map_program.source_independent_loop0 constraints templates initial 0#usize
      ⦃ result => result = true → initial = true ∧
        ∀ constraint ∈ constraints.val, ExpressionIndependent templates.val constraint.remainder ⦄ := by
  unfold policy_map_program.source_independent_loop0
  apply loop.spec_decr_nat
    (measure := fun s : Bool × Std.Usize => constraints.val.length - s.2.val)
    (inv := fun s => s.2.val ≤ constraints.val.length ∧ (s.1 = true → initial = true ∧
      SourcePrefix (fun constraint => ExpressionIndependent templates.val constraint.remainder) constraints.val s.2.val))
  · rintro ⟨valid, index⟩ ⟨hile, hbefore⟩
    dsimp only at *
    unfold policy_map_program.source_independent_loop0.body
    by_cases hlt : index < alloc.vec.Vec.len constraints
    · rw [ite_eq_left hlt]
      have hi : index.val < constraints.val.length := by simpa [alloc.vec.Vec.len] using hlt
      cases valid with
      | false => simp
      | true =>
        simp only [↓reduceIte, alloc.vec.Vec.index_slice_index]
        rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec constraints index hi), ok_bind]
        apply WP.spec_bind (program_independent_spec (constraints.val[index.val]'hi).remainder templates htemplates)
        intro nextValid hvalid
        apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
        intro next hn
        have hv : next.val = index.val + 1 := by simpa using hn
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro accepted
        refine ⟨(hbefore rfl).1, ?_⟩
        rw [hv, source_prefix_succ _ _ _ hi]
        exact ⟨(hbefore rfl).2, hvalid.mp accepted⟩
    · rw [ite_eq_right hlt, spec_ok]
      have hend : index.val = constraints.val.length := by
        have : ¬index.val < constraints.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      intro accepted
      exact ⟨(hbefore accepted).1, (source_prefix_all _ _).mp (by simpa only [hend] using (hbefore accepted).2)⟩
  · simp [SourcePrefix]

def SourceIndependent (program : policy_invariant.InvariantProgram) (templates : List Std.Usize) : Prop :=
  ExpressionIndependent templates program.wealth.remainder ∧
    (∀ constraint ∈ program.initial.val, ExpressionIndependent templates constraint.remainder) ∧
    ∀ constraint ∈ program.premises.val, ExpressionIndependent templates constraint.remainder

theorem source_independent_spec (program : policy_invariant.InvariantProgram) (templates : Slice Std.Usize)
    (hinitial : program.initial.val.length < Usize.max) (hpremises : program.premises.val.length < Usize.max)
    (htemplates : templates.val.length < Usize.max) :
    policy_map_program.source_independent program templates
      ⦃ result => result = true → SourceIndependent program templates.val ⦄ := by
  unfold policy_map_program.source_independent
  apply WP.spec_bind (program_independent_spec program.wealth.remainder templates htemplates)
  intro wealth hwealth
  apply WP.spec_bind (source_constraints_independent_spec program.initial templates wealth hinitial htemplates)
  intro initial hinitialResult
  have same : policy_map_program.source_independent_loop1 program.premises templates initial 0#usize =
      policy_map_program.source_independent_loop0 program.premises templates initial 0#usize := rfl
  rw [same]
  apply spec_mono (source_constraints_independent_spec program.premises templates initial hpremises htemplates)
  intro result hpremisesResult accepted
  have hi := hinitialResult (hpremisesResult accepted).1
  exact ⟨hwealth.mp hi.1, hi.2, (hpremisesResult accepted).2⟩

theorem event_expressions_independent_spec (expressions : alloc.vec.Vec Expression)
    (templates : Slice Std.Usize) (initial : Bool)
    (hcount : expressions.val.length < Usize.max) (htemplates : templates.val.length < Usize.max) :
    policy_map_program.event_independent_loop0 templates expressions initial 0#usize
      ⦃ result => result = true → initial = true ∧
        ∀ expression ∈ expressions.val, ExpressionIndependent templates.val expression ⦄ := by
  unfold policy_map_program.event_independent_loop0
  apply loop.spec_decr_nat
    (measure := fun s : Bool × Std.Usize => expressions.val.length - s.2.val)
    (inv := fun s => s.2.val ≤ expressions.val.length ∧ (s.1 = true → initial = true ∧
      SourcePrefix (ExpressionIndependent templates.val) expressions.val s.2.val))
  · rintro ⟨valid, index⟩ ⟨hile, hbefore⟩
    dsimp only at *
    unfold policy_map_program.event_independent_loop0.body
    by_cases hlt : index < alloc.vec.Vec.len expressions
    · rw [ite_eq_left hlt]
      have hi : index.val < expressions.val.length := by simpa [alloc.vec.Vec.len] using hlt
      cases valid with
      | false => simp
      | true =>
        simp only [↓reduceIte, alloc.vec.Vec.index_slice_index]
        rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec expressions index hi), ok_bind]
        apply WP.spec_bind (program_independent_spec (expressions.val[index.val]'hi) templates htemplates)
        intro nextValid hvalid
        apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
        intro next hn
        have hv : next.val = index.val + 1 := by simpa using hn
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro accepted
        refine ⟨(hbefore rfl).1, ?_⟩
        rw [hv, source_prefix_succ _ _ _ hi]
        exact ⟨(hbefore rfl).2, hvalid.mp accepted⟩
    · rw [ite_eq_right hlt, spec_ok]
      have hend : index.val = expressions.val.length := by
        have : ¬index.val < expressions.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      intro accepted
      exact ⟨(hbefore accepted).1, (source_prefix_all _ _).mp (by simpa only [hend] using (hbefore accepted).2)⟩
  · simp [SourcePrefix]

theorem event_globals_independent_spec (globals : alloc.vec.Vec Std.Usize) (templates : Slice Std.Usize)
    (update : policy_invariant.EventUpdate) (initial : Bool)
    (hcount : globals.val.length < Usize.max) (htemplates : templates.val.length < Usize.max)
    (hindices : ∀ coordinate ∈ globals.val, coordinate.val < update.substitution.val.length) :
    policy_map_program.event_independent_loop1 globals templates update initial 0#usize
      ⦃ result => result = true → initial = true ∧
        ∀ coordinate ∈ globals.val, ExpressionIndependent templates.val
          (expressionAt update.substitution.val coordinate.val) ⦄ := by
  unfold policy_map_program.event_independent_loop1
  apply loop.spec_decr_nat
    (measure := fun s : Bool × Std.Usize => globals.val.length - s.2.val)
    (inv := fun s => s.2.val ≤ globals.val.length ∧ (s.1 = true → initial = true ∧
      SourcePrefix (fun coordinate => ExpressionIndependent templates.val
        (expressionAt update.substitution.val coordinate.val)) globals.val s.2.val))
  · rintro ⟨valid, index⟩ ⟨hile, hbefore⟩
    dsimp only at *
    unfold policy_map_program.event_independent_loop1.body
    by_cases hlt : index < alloc.vec.Vec.len globals
    · rw [ite_eq_left hlt]
      have hi : index.val < globals.val.length := by simpa [alloc.vec.Vec.len] using hlt
      cases valid with
      | false => simp
      | true =>
        simp only [↓reduceIte, alloc.vec.Vec.index_slice_index]
        rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec globals index hi), ok_bind]
        have hc := hindices _ (List.getElem_mem hi)
        rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec update.substitution (globals.val[index.val]'hi) hc), ok_bind]
        apply WP.spec_bind (program_independent_spec (update.substitution.val[(globals.val[index.val]'hi).val]'hc)
          templates htemplates)
        intro nextValid hvalid
        apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
        intro next hn
        have hv : next.val = index.val + 1 := by simpa using hn
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro accepted
        refine ⟨(hbefore rfl).1, ?_⟩
        rw [hv, source_prefix_succ _ _ _ hi]
        refine ⟨(hbefore rfl).2, ?_⟩
        simpa only [expressionAt, List.getD_eq_getElem _ _ hc, ExpressionIndependent] using hvalid.mp accepted
    · rw [ite_eq_right hlt, spec_ok]
      have hend : index.val = globals.val.length := by
        have : ¬index.val < globals.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      intro accepted
      exact ⟨(hbefore accepted).1, (source_prefix_all _ _).mp (by simpa only [hend] using (hbefore accepted).2)⟩
  · simp [SourcePrefix]

theorem cash_expressions_independent_spec (cash : alloc.vec.Vec policy_invariant.CashMaintenance)
    (part : Std.Usize) (hi : part.val < cash.val.length) (templates : Slice Std.Usize) (initial : Bool)
    (hcount : (cash.val[part.val]'hi).required.val.length < Usize.max)
    (htemplates : templates.val.length < Usize.max) :
    policy_map_program.event_independent_loop2_loop0 templates cash initial part 0#usize
      ⦃ result => result = true → initial = true ∧
        ∀ expression ∈ (cash.val[part.val]'hi).required.val, ExpressionIndependent templates.val expression ⦄ := by
  have same : policy_map_program.event_independent_loop2_loop0 templates cash initial part 0#usize =
      policy_map_program.event_independent_loop0 templates (cash.val[part.val]'hi).required initial 0#usize := by
    unfold policy_map_program.event_independent_loop2_loop0 policy_map_program.event_independent_loop0
    congr 1
    funext state
    rcases state with ⟨valid, index⟩
    simp only [policy_map_program.event_independent_loop2_loop0.body,
      alloc.vec.Vec.index_slice_index,
      eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec cash part hi), ok_bind,
      policy_map_program.event_independent_loop0.body]
  rw [same]
  exact event_expressions_independent_spec _ templates initial hcount htemplates

theorem event_cash_independent_spec (cash : alloc.vec.Vec policy_invariant.CashMaintenance)
    (templates : Slice Std.Usize) (initial : Bool)
    (hcount : cash.val.length < Usize.max)
    (hrequired : ∀ account ∈ cash.val, account.required.val.length < Usize.max)
    (htemplates : templates.val.length < Usize.max) :
    policy_map_program.event_independent_loop2 templates cash initial 0#usize
      ⦃ result => result = true → initial = true ∧
        ∀ account ∈ cash.val, ∀ expression ∈ account.required.val, ExpressionIndependent templates.val expression ⦄ := by
  unfold policy_map_program.event_independent_loop2
  apply loop.spec_decr_nat
    (measure := fun s : Bool × Std.Usize => cash.val.length - s.2.val)
    (inv := fun s => s.2.val ≤ cash.val.length ∧ (s.1 = true → initial = true ∧
      SourcePrefix (fun account => ∀ expression ∈ account.required.val,
        ExpressionIndependent templates.val expression) cash.val s.2.val))
  · rintro ⟨valid, index⟩ ⟨hile, hbefore⟩
    dsimp only at *
    unfold policy_map_program.event_independent_loop2.body
    by_cases hlt : index < alloc.vec.Vec.len cash
    · rw [ite_eq_left hlt]
      have hi : index.val < cash.val.length := by simpa [alloc.vec.Vec.len] using hlt
      cases valid with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        apply WP.spec_bind (cash_expressions_independent_spec cash index hi templates true
          (hrequired _ (List.getElem_mem hi)) htemplates)
        intro nextValid hvalid
        apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
        intro next hn
        have hv : next.val = index.val + 1 := by simpa using hn
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro accepted
        refine ⟨(hbefore rfl).1, ?_⟩
        rw [hv, source_prefix_succ _ _ _ hi]
        exact ⟨(hbefore rfl).2, (hvalid accepted).2⟩
    · rw [ite_eq_right hlt, spec_ok]
      have hend : index.val = cash.val.length := by
        have : ¬index.val < cash.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      intro accepted
      exact ⟨(hbefore accepted).1, (source_prefix_all _ _).mp (by simpa only [hend] using (hbefore accepted).2)⟩
  · simp [SourcePrefix]

structure EventIndependent (program : policy_invariant.InvariantProgram)
    (event : policy_invariant.InvariantEvent) (templates : List Std.Usize) (wf : TransitionWF event.transition) : Prop where
  update : ∃ original : policy_invariant.EventUpdate,
    EventUpdateResult program.dimension (alloc.vec.Vec.deref event.updated) event.transition wf (.Some original) ∧
    ∀ coordinate ∈ program.state.val,
      ExpressionIndependent templates (expressionAt original.substitution.val coordinate.val)
  elapsed : ExpressionIndependent templates event.transition.elapsed
  support : ∀ expression ∈ event.transition.constraints.val, ExpressionIndependent templates expression
  cash : ∀ account ∈ event.cash.val, ∀ expression ∈ account.required.val, ExpressionIndependent templates expression

theorem event_independent_spec (program : policy_invariant.InvariantProgram) (index : Std.Usize)
    (hi : index.val < program.events.val.length) (templates : Slice Std.Usize)
    (wf : TransitionWF (program.events.val[index.val]'hi).transition)
    (hdimension : program.dimension.val < Usize.max) (hstate : program.state.val.length < Usize.max)
    (hglobals : ∀ coordinate ∈ program.state.val, coordinate.val < program.dimension.val)
    (hupdated : (program.events.val[index.val]'hi).updated.val.length < Usize.max)
    (hpaths : ∀ path ∈ (program.events.val[index.val]'hi).transition.coordinates.val, path.postings.val.length < Usize.max)
    (hsupport : (program.events.val[index.val]'hi).transition.constraints.val.length < Usize.max)
    (hcash : (program.events.val[index.val]'hi).cash.val.length < Usize.max)
    (hrequired : ∀ account ∈ (program.events.val[index.val]'hi).cash.val, account.required.val.length < Usize.max)
    (htemplates : templates.val.length < Usize.max) :
    policy_map_program.event_independent program index templates
      ⦃ result => result = true → EventIndependent program (program.events.val[index.val]'hi) templates.val wf ⦄ := by
  unfold policy_map_program.event_independent
  simp only [alloc.vec.Vec.index_slice_index]
  rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec program.events index hi), ok_bind]
  apply WP.spec_bind (event_update_spec program.dimension
    (alloc.vec.Vec.deref (program.events.val[index.val]'hi).updated)
    (program.events.val[index.val]'hi).transition wf hdimension
    (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hupdated) hpaths)
  intro result hresult
  cases result with
  | None => simp
  | Some original =>
    apply WP.spec_bind (program_independent_spec (program.events.val[index.val]'hi).transition.elapsed templates htemplates)
    intro elapsed helapsed
    apply WP.spec_bind (event_expressions_independent_spec (program.events.val[index.val]'hi).transition.constraints
      templates elapsed hsupport htemplates)
    intro support hsupportResult
    apply WP.spec_bind (event_globals_independent_spec program.state templates original support hstate htemplates (by
      intro coordinate hcoordinate
      rw [hresult.2.2.1.1]
      exact hglobals coordinate hcoordinate))
    intro globals hglobalsResult
    apply spec_mono (event_cash_independent_spec (program.events.val[index.val]'hi).cash templates globals
      hcash hrequired htemplates)
    intro accepted haccepted passed
    have hg := hglobalsResult (haccepted passed).1
    have hs := hsupportResult hg.1
    exact ⟨⟨original, hresult, hg.2⟩, helapsed.mp hs.1, hs.2, (haccepted passed).2⟩

end SemArb.Realization.PolicyMapIndependence
