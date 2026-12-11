import SemArb.Realization.PolicyCondition
import SemArb.Realization.PolicyEvent

/-! The extracted conditional-claim constructor keeps the original coefficient
vectors and box, rewrites only the selected comparison, and appends its own
halfspace. These identities do not assume that the branch is economically safe. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000

namespace SemArb.Realization.PolicyConditionClaims

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.PolicyOperator
open SemArb.Realization.PolicyInvariant SemArb.Realization.PolicyCondition
open SemArb.Realization.PolicyState SemArb.Realization.PolicyStateCost
open SemArb.Realization.PolicyEvent

noncomputable section

def conditionedConstraint (left right : Expression) (whenLe : Bool)
    (original : policy_invariant.StateConstraint) : policy_invariant.StateConstraint :=
  { coefficients := original.coefficients,
    remainder := conditionExpression left right whenLe original.remainder }

def branchGuard (left right : Expression) (whenLe : Bool) : Expression :=
  if whenLe then .Add right (.Neg left) else .Add left (.Neg right)

theorem conditioned_constraint_resources (left right : Expression) (whenLe : Bool)
    (original : policy_invariant.StateConstraint) (B : Nat)
    (resources : ConstraintResources original B) :
    ConstraintResources (conditionedConstraint left right whenLe original) B :=
  ⟨resources.1, condition_expression_wf left right whenLe original.remainder resources.2⟩

theorem conditioned_constraint_cost (left right : Expression) (whenLe : Bool)
    (original : policy_invariant.StateConstraint) (B : Nat) :
    expressionCost B (conditionedConstraint left right whenLe original).remainder ≤
      expressionCost B original.remainder :=
  condition_expression_cost left right whenLe original.remainder B

theorem conditioned_constraint_value (state : List Std.Usize) (left right : Expression)
    (whenLe : Bool) (original : policy_invariant.StateConstraint)
    (originalWF : ScalarExprWF original.remainder) (env : Std.Usize → ℚ)
    (branch : BranchHolds left right whenLe env) :
    constraintValue state (conditionedConstraint left right whenLe original) env =
      constraintValue state original env := by
  change expressionValue (conditionExpression left right whenLe original.remainder) env +
      linearPrefix state (PolicyInvariant.coefficientAt original) state.length env =
    expressionValue original.remainder env +
      linearPrefix state (PolicyInvariant.coefficientAt original) state.length env
  rw [condition_expression_value left right whenLe original.remainder originalWF env branch]

theorem branch_guard_wf (left right : Expression) (whenLe : Bool)
    (leftWF : ScalarExprWF left) (rightWF : ScalarExprWF right) :
    ScalarExprWF (branchGuard left right whenLe) := by
  cases whenLe <;> simp only [branchGuard, Bool.false_eq_true, ↓reduceIte, ScalarExprWF]
  · exact ⟨leftWF, rightWF⟩
  · exact ⟨rightWF, leftWF⟩

theorem branch_guard_nonnegative (left right : Expression) (whenLe : Bool)
    (leftWF : ScalarExprWF left) (rightWF : ScalarExprWF right)
    (env : Std.Usize → ℚ) (branch : BranchHolds left right whenLe env) :
    0 ≤ expressionValue (branchGuard left right whenLe) env := by
  have wf := branch_guard_wf left right whenLe leftWF rightWF
  rw [expressionValue, dite_eq_left wf]
  cases whenLe <;>
    simp only [branchGuard, BranchHolds, Bool.false_eq_true, ↓reduceIte,
      expressionValue, absScalarExpr, SemArb.World.ScalarExpr.eval,
      dite_eq_left leftWF, dite_eq_left rightWF] at * <;> linarith

theorem condition_constraint_spec (state : Slice Std.Usize)
    (constraint : policy_invariant.StateConstraint) (dimension : Std.Usize)
    (left right : Expression) (whenLe : Bool) :
    policy_invariant.condition_constraint state constraint dimension left right whenLe ⦃ result =>
      match result with
      | .None => True
      | .Some conditioned => conditioned = conditionedConstraint left right whenLe constraint ⦄ := by
  unfold policy_invariant.condition_constraint
  apply WP.spec_bind (expression_in_dimension_spec constraint.remainder dimension)
  intro valid hvalid
  by_cases lengths : alloc.vec.Vec.len constraint.coefficients = Slice.len state
  · cases valid with
    | false => simp [lengths]
    | true =>
      simp only [lengths, decide_true, Bool.and_self, ↓reduceIte]
      rw [vector_clone_eq num.Q.Insts.CoreCloneClone constraint.coefficients
        (fun q _ => q_clone_eq q)]
      simp only [ok_bind, condition_expression_eq, spec_ok, conditionedConstraint]
  · simp [lengths]

private theorem bind_pair_spec {A B C : Type} {command : Result (A × B)}
    {next : A → B → Result C} {before : A × B → Prop} {after : C → Prop}
    (hcommand : command ⦃ before ⦄) (hnext : ∀ a b, before (a, b) → next a b ⦃ after ⦄) :
    (do let (a, b) ← command; next a b) ⦃ after ⦄ :=
  WP.spec_bind hcommand (fun ⟨a, b⟩ hab => hnext a b hab)

theorem condition_premises_spec (state : Slice Std.Usize)
    (premises : Slice policy_invariant.StateConstraint) (bounds : Slice Bound)
    (left right : Expression) (whenLe : Bool)
    (premiseLength : premises.val.length < Usize.max) :
    policy_invariant.condition_implication_loop0 state premises bounds left right whenLe
      (alloc.vec.Vec.new policy_invariant.StateConstraint) 0#usize true ⦃ result =>
        result.2 = true → result.1.val =
          premises.val.map (conditionedConstraint left right whenLe) ⦄ := by
  unfold policy_invariant.condition_implication_loop0
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec policy_invariant.StateConstraint × Std.Usize × Bool =>
      premises.val.length - s.2.1.val)
    (inv := fun s : alloc.vec.Vec policy_invariant.StateConstraint × Std.Usize × Bool =>
      s.2.1.val ≤ premises.val.length ∧ (s.2.2 = true →
        s.1.val = (premises.val.take s.2.1.val).map (conditionedConstraint left right whenLe)))
  · rintro ⟨out, i, valid⟩ ⟨ile, through⟩
    dsimp only at *
    unfold policy_invariant.condition_implication_loop0.body
    by_cases inside : i < Slice.len premises
    · rw [ite_eq_left inside]
      have index : i.val < premises.val.length := by simpa [Slice.len] using inside
      cases valid with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        rw [eq_ok_of_spec_eq (Slice.index_usize_spec premises i index)]
        simp only [ok_bind]
        apply WP.spec_bind (condition_constraint_spec state (premises.val[i.val]'index)
          (Slice.len bounds) left right whenLe)
        intro conditioned hconditioned
        cases conditioned with
        | None =>
          simp only [ok_bind]
          apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
          intro next hnext
          have nextValue : next.val = i.val + 1 := by simpa using hnext
          rw [spec_ok]
          dsimp only
          exact ⟨⟨by omega, by simp⟩, by omega⟩
        | Some value =>
          have previous := through rfl
          have outLength : out.val.length = i.val := by
            simp only [previous, List.length_map, List.length_take, Nat.min_eq_left ile]
          have step : (do
              let appended ← alloc.vec.Vec.push out value
              ok (appended, true)) ⦃ result => result.2 = true ∧
                result.1.val = (premises.val.take (i.val + 1)).map
                  (conditionedConstraint left right whenLe) ⦄ := by
            apply WP.spec_bind (alloc.vec.Vec.push_spec out value (by omega))
            intro appended happended
            rw [spec_ok]
            refine ⟨rfl, ?_⟩
            rw [happended, previous, List.take_succ_eq_append_getElem index,
              List.map_append, List.map_singleton, hconditioned]
          apply bind_pair_spec step
          intro appended nextValid hnextValid
          obtain ⟨rfl, appendedList⟩ := hnextValid
          apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
          intro next hnext
          have nextValue : next.val = i.val + 1 := by simpa using hnext
          rw [spec_ok]
          dsimp only
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          intro _
          simpa only [nextValue] using appendedList
    · rw [ite_eq_right inside, spec_ok]
      have finished : i.val = premises.val.length := by
        have : ¬i.val < premises.val.length := by simpa [Slice.len] using inside
        omega
      simpa only [finished, List.take_length] using through
  · simp [alloc.vec.Vec.new]

theorem condition_bounds_spec (bounds : Slice Bound)
    (boundsLength : bounds.val.length < Usize.max) :
    policy_invariant.condition_implication_loop1 bounds (alloc.vec.Vec.new Bound) 0#usize ⦃ output =>
      output.val = bounds.val ⦄ := by
  unfold policy_invariant.condition_implication_loop1
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec Bound × Std.Usize => bounds.val.length - s.2.val)
    (inv := fun s : alloc.vec.Vec Bound × Std.Usize => s.2.val ≤ bounds.val.length ∧
      s.1.val = bounds.val.take s.2.val)
  · rintro ⟨out, i⟩ ⟨ile, previous⟩
    dsimp only at *
    unfold policy_invariant.condition_implication_loop1.body
    by_cases inside : i < Slice.len bounds
    · rw [ite_eq_left inside]
      have index : i.val < bounds.val.length := by simpa [Slice.len] using inside
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec bounds i index)]
      simp only [ok_bind, bound_clone_eq]
      have outLength : out.val.length = i.val := by simp [previous, Nat.min_eq_left ile]
      apply WP.spec_bind (alloc.vec.Vec.push_spec out _ (by omega))
      intro appended happended
      apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
      intro next hnext
      have nextValue : next.val = i.val + 1 := by simpa using hnext
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [happended, previous, nextValue, List.take_succ_eq_append_getElem index]
    · rw [ite_eq_right inside, spec_ok]
      have finished : i.val = bounds.val.length := by
        have : ¬i.val < bounds.val.length := by simpa [Slice.len] using inside
        omega
      simpa only [finished, List.take_length] using previous
  · simp [alloc.vec.Vec.new]

def ConditionedImplication (state : Slice Std.Usize) (target : policy_invariant.StateConstraint)
    (premises : Slice policy_invariant.StateConstraint) (bounds : Slice Bound)
    (left right : Expression) (whenLe : Bool) (B : Nat)
    (child : policy_invariant.Implication) : Prop :=
  child.target = conditionedConstraint left right whenLe target ∧
  ∃ guard, FormRep state.val (expressionValue (branchGuard left right whenLe))
      (formLimbCap (branchGuard left right whenLe)) guard ∧
    expressionCost B guard.remainder ≤ remainderCost B (branchGuard left right whenLe) ∧
    child.premises.val = premises.val.map (conditionedConstraint left right whenLe) ++ [guard] ∧
    child.bounds.val = bounds.val

/-- The actual Rust helper retains the original box and coefficient vectors and
adds precisely one checked source comparison, with no premise borrowed from the
conclusion. Invalid source coordinates return no child. -/
theorem condition_implication_spec (state : Slice Std.Usize)
    (target : policy_invariant.StateConstraint) (premises : Slice policy_invariant.StateConstraint)
    (bounds : Slice Bound) (left right : Expression) (whenLe : Bool) (B : Nat)
    (leftWF : ScalarExprWF left) (rightWF : ScalarExprWF right)
    (stateLength : state.val.length < Usize.max)
    (premiseLength : premises.val.length < Usize.max)
    (boundsLength : bounds.val.length < Usize.max)
    (capacity : 2 * (formLimbCap (branchGuard left right whenLe) + 1) + 4 < Usize.max) :
    policy_invariant.condition_implication state target premises bounds left right whenLe ⦃ result =>
      match result with
      | .None => True
      | .Some child => ConditionedImplication state target premises bounds left right whenLe B child ⦄ := by
  unfold policy_invariant.condition_implication
  apply WP.spec_bind (state_indices_valid_spec (Slice.len bounds) state stateLength)
  intro validState hvalidState
  cases validState with
  | false => simp
  | true =>
    simp only [↓reduceIte]
    apply WP.spec_bind (expression_in_dimension_spec left (Slice.len bounds))
    intro validLeft hvalidLeft
    cases validLeft with
    | false => simp
    | true =>
      simp only [↓reduceIte]
      apply WP.spec_bind (expression_in_dimension_spec right (Slice.len bounds))
      intro validRight hvalidRight
      cases validRight with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        by_cases different : alloc.vec.Vec.len target.coefficients != Slice.len state
        · simp [different]
        · rw [ite_eq_right different]
          apply WP.spec_bind (expression_in_dimension_spec target.remainder (Slice.len bounds))
          intro validTarget hvalidTarget
          cases validTarget with
          | false => simp
          | true =>
            simp only [↓reduceIte]
            apply bind_pair_spec (condition_premises_spec state premises bounds left right whenLe premiseLength)
            intro childPremises validPremises hchildPremises
            cases validPremises with
            | false => simp
            | true =>
              simp only [↓reduceIte]
              have comparison : (if whenLe then policy_operator.subtract_expression right left
                  else policy_operator.subtract_expression left right) = ok (branchGuard left right whenLe) := by
                cases whenLe <;> simp only [Bool.false_eq_true, ↓reduceIte, branchGuard, subtract_expression_eq]
              rw [comparison]
              simp only [ok_bind]
              apply WP.spec_bind (state_form_storage_spec state (branchGuard left right whenLe) B
                (branch_guard_wf left right whenLe leftWF rightWF) stateLength capacity)
              intro guard hguard
              have premiseList := hchildPremises rfl
              have childLength : childPremises.val.length = premises.val.length := by simp [premiseList]
              apply WP.spec_bind (alloc.vec.Vec.push_spec childPremises guard (by omega))
              intro appended happended
              apply WP.spec_bind (condition_bounds_spec bounds boundsLength)
              intro childBounds hchildBounds
              rw [vector_clone_eq num.Q.Insts.CoreCloneClone target.coefficients (fun q _ => q_clone_eq q)]
              simp only [ok_bind, condition_expression_eq, spec_ok]
              exact ⟨rfl, guard, hguard.1, hguard.2, by rw [happended, premiseList], hchildBounds⟩

end
end SemArb.Realization.PolicyConditionClaims
