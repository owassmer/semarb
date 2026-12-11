import SemArb.Realization.PolicyStateCost
import SemArb.Realization.PolicyEvent
import SemArb.Realization.PolicyInvariantProgram

/-! Original event conditions enter the implication premises exactly once. The lowering
retains their shared coordinates and establishes equivalence for every source valuation. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace SemArb.Realization.PolicySourceConstraints

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.PolicyOperator
open SemArb.Realization.PolicyInvariant SemArb.Realization.PolicyInvariantProgram
open SemArb.Realization.PolicyEvent SemArb.Realization.PolicyState
open SemArb.Realization.PolicyStateCost

private theorem bind_pair_spec {A B C : Type} {command : Result (A × B)}
    {next : A → B → Result C} {before : A × B → Prop} {after : C → Prop}
    (hcommand : command ⦃ before ⦄) (hnext : ∀ a b, before (a, b) → next a b ⦃ after ⦄) :
    (do let (a, b) ← command; next a b) ⦃ after ⦄ :=
  WP.spec_bind hcommand (fun ⟨a, b⟩ hab => hnext a b hab)

def sourceAt (sources : List Expression) (index : Nat) : Expression :=
  sources.getD index (.Const .Zero)

def formAt (forms : List policy_invariant.StateConstraint) (index : Nat) : policy_invariant.StateConstraint :=
  forms.getD index ⟨alloc.vec.Vec.new num.Q, .Const .Zero⟩

def SourceForm (dimension : Std.Usize) (state : List Std.Usize) (B : Nat)
    (source : Expression) (form : policy_invariant.StateConstraint) : Prop :=
  ExpressionInDimension dimension source ∧
  FormRep state (expressionValue source) (formLimbCap source) form ∧
  expressionCost B form.remainder ≤ remainderCost B source

def SourceForms (dimension : Std.Usize) (state : List Std.Usize)
    (sources : List Expression) (B count : Nat) (forms : alloc.vec.Vec policy_invariant.StateConstraint) : Prop :=
  forms.val.length = count ∧ ∀ j, j < count →
    SourceForm dimension state B (sourceAt sources j) (formAt forms.val j)

theorem source_forms_extend (dimension : Std.Usize) (state : List Std.Usize)
    (sources : List Expression) (B count : Nat)
    (before after : alloc.vec.Vec policy_invariant.StateConstraint) (added : policy_invariant.StateConstraint)
    (hbefore : SourceForms dimension state sources B count before)
    (hadded : SourceForm dimension state B (sourceAt sources count) added)
    (hafter : after.val = before.val ++ [added]) :
    SourceForms dimension state sources B (count + 1) after := by
  refine ⟨by simp [hafter, hbefore.1], ?_⟩
  intro j hj
  by_cases heq : j = count
  · subst j
    simpa [formAt, hafter, List.getD_append_right, hbefore.1] using hadded
  · have hjb : j < before.val.length := by have := hbefore.1; omega
    have hsame : formAt after.val j = formAt before.val j := by
      unfold formAt
      rw [hafter, List.getD_append _ _ _ _ hjb]
    rw [hsame]
    exact hbefore.2 j (by omega)

theorem source_forms_hold_iff (dimension : Std.Usize) (state : List Std.Usize)
    (sources : List Expression) (B : Nat) (forms : alloc.vec.Vec policy_invariant.StateConstraint)
    (hforms : SourceForms dimension state sources B sources.length forms) (env : Std.Usize → ℚ) :
    ConstraintsHold state forms.val env ↔ ∀ source ∈ sources, 0 ≤ expressionValue source env := by
  constructor
  · intro hholds source hsource
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hsource
    have hjf : j < forms.val.length := by have := hforms.1; omega
    have hform := hforms.2 j hj
    have hvalue := hform.2.1.2.2 env
    have hpositive := hholds (forms.val[j]'hjf) (List.getElem_mem hjf)
    simp only [sourceAt, formAt, List.getD_eq_getElem _ _ hj,
      List.getD_eq_getElem _ _ hjf] at hvalue
    rwa [hvalue] at hpositive
  · intro hsources form hform
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hform
    have hjs : j < sources.length := by have := hforms.1; omega
    have hvalue := (hforms.2 j hjs).2.1.2.2 env
    have hpositive := hsources (sources[j]'hjs) (List.getElem_mem hjs)
    simp only [sourceAt, formAt, List.getD_eq_getElem _ _ hj,
      List.getD_eq_getElem _ _ hjs] at hvalue
    rw [hvalue]
    exact hpositive

theorem transition_constraints_loop_spec (dimension : Std.Usize) (state : Slice Std.Usize)
    (transition : policy_operator.SymbolicTransition) (B : Nat)
    (hwf : InputsWF transition.constraints.val) (hslen : state.val.length < Usize.max)
    (hclen : transition.constraints.val.length < Usize.max)
    (hcap : ∀ source ∈ transition.constraints.val, 2 * (formLimbCap source + 1) + 4 < Usize.max) :
    policy_invariant.transition_constraints_loop dimension state transition
      (alloc.vec.Vec.new policy_invariant.StateConstraint) 0#usize true ⦃ result => result.2 = true →
        SourceForms dimension state.val transition.constraints.val B transition.constraints.val.length result.1 ⦄ := by
  unfold policy_invariant.transition_constraints_loop
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec policy_invariant.StateConstraint × Std.Usize × Bool =>
      transition.constraints.val.length - s.2.1.val)
    (inv := fun s : alloc.vec.Vec policy_invariant.StateConstraint × Std.Usize × Bool =>
      s.2.1.val ≤ transition.constraints.val.length ∧ (s.2.2 = true →
        SourceForms dimension state.val transition.constraints.val B s.2.1.val s.1))
  · rintro ⟨forms, i, valid⟩ ⟨hile, hthrough⟩
    dsimp only at *
    unfold policy_invariant.transition_constraints_loop.body
    by_cases hlt : i < alloc.vec.Vec.len transition.constraints
    · rw [ite_eq_left hlt]
      have hi : i.val < transition.constraints.val.length := by simpa [alloc.vec.Vec.len] using hlt
      cases valid with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        rw [alloc.vec.Vec.index_slice_index,
          eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec transition.constraints i hi)]
        simp only [ok_bind]
        apply WP.spec_bind (expression_in_dimension_spec (transition.constraints.val[i.val]'hi) dimension)
        intro inDimension hinDimension
        cases inDimension with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ok_bind]
          apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
          intro i1 hi1
          have hi1v : i1.val = i.val + 1 := by simpa using hi1
          rw [spec_ok]
          dsimp only
          exact ⟨⟨by omega, by simp⟩, by omega⟩
        | true =>
          simp only [↓reduceIte]
          have hbefore := hthrough rfl
          have hstep : (do
              let form ← policy_state.state_form state (transition.constraints.val[i.val]'hi)
              let next ← alloc.vec.Vec.push forms form
              ok (next, true)) ⦃ result => result.2 = true ∧
                SourceForms dimension state.val transition.constraints.val B (i.val + 1) result.1 ⦄ := by
            apply WP.spec_bind (state_form_storage_spec state (transition.constraints.val[i.val]'hi) B
              (hwf _ (List.getElem_mem hi)) hslen (hcap _ (List.getElem_mem hi)))
            intro form hform
            apply WP.spec_bind (alloc.vec.Vec.push_spec forms form (by have := hbefore.1; omega))
            intro next hnext
            rw [spec_ok]
            refine ⟨rfl, source_forms_extend dimension state.val transition.constraints.val B i.val
              forms next form hbefore ?_ hnext⟩
            simpa only [sourceAt, List.getD_eq_getElem _ _ hi] using
              (show SourceForm dimension state.val B (transition.constraints.val[i.val]'hi) form from
                ⟨hinDimension.mp rfl, hform⟩)
          apply bind_pair_spec hstep
          intro next nextValid hnext
          rcases hnext with ⟨rfl, hnext⟩
          apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
          intro i1 hi1
          have hi1v : i1.val = i.val + 1 := by simpa using hi1
          rw [spec_ok]
          dsimp only
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          intro _
          simpa only [hi1v] using hnext
    · rw [ite_eq_right hlt, spec_ok]
      have hend : i.val = transition.constraints.val.length := by
        have : ¬i.val < transition.constraints.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      simpa only [hend] using hthrough
  · simp [SourceForms]

def SourceConstraintsResult (dimension : Std.Usize) (state : Slice Std.Usize)
    (transition : policy_operator.SymbolicTransition) (B : Nat) :
    opt.Opt (alloc.vec.Vec policy_invariant.StateConstraint) → Prop
  | .None => True
  | .Some forms => StatePrefix dimension state state.val.length ∧
      SourceForms dimension state.val transition.constraints.val B transition.constraints.val.length forms

/-- The actual Rust constructor validates and lowers every original source condition.
Its accepted result is equivalent on the original joint input environment. -/
theorem transition_constraints_spec (dimension : Std.Usize) (state : Slice Std.Usize)
    (transition : policy_operator.SymbolicTransition) (B : Nat)
    (hwf : InputsWF transition.constraints.val) (hslen : state.val.length < Usize.max)
    (hclen : transition.constraints.val.length < Usize.max)
    (hcap : ∀ source ∈ transition.constraints.val, 2 * (formLimbCap source + 1) + 4 < Usize.max) :
    policy_invariant.transition_constraints dimension state transition ⦃ result =>
      SourceConstraintsResult dimension state transition B result ⦄ := by
  unfold policy_invariant.transition_constraints
  apply WP.spec_bind (state_indices_valid_spec dimension state hslen)
  intro valid hvalid
  cases valid with
  | false => simp [SourceConstraintsResult]
  | true =>
    simp only [↓reduceIte]
    apply bind_pair_spec (transition_constraints_loop_spec dimension state transition B hwf hslen hclen hcap)
    intro forms valid hforms
    cases valid with
    | false => simp [SourceConstraintsResult]
    | true =>
      simp only [↓reduceIte, spec_ok, SourceConstraintsResult]
      exact ⟨hvalid.mp rfl, hforms rfl⟩

end SemArb.Realization.PolicySourceConstraints
