import SemArb.Realization.PolicyEventUpdate

/-! State constraints are pulled back through the actual original joint event. Linear
coefficients remain explicit so the exact implication checker can cancel unbounded state. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace SemArb.Realization.PolicyTransition

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.LinearKernel
open SemArb.Realization.PolicyOperator SemArb.Realization.PolicyInvariant
open SemArb.Realization.PolicyEvent SemArb.Realization.PolicyEventUpdate
open scoped BigOperators

def weightedIncrement (state updated : List Std.Usize) (constraint : policy_invariant.StateConstraint)
    (transition : policy_operator.SymbolicTransition) (hwf : TransitionWF transition)
    (count : Nat) (env : Std.Usize → ℚ) : ℚ :=
  ∑ j ∈ Finset.range count,
    coordinateCoefficient state (coefficientAt constraint) (updated.getD j 0#usize) * nativeIncrementAt transition hwf j env

def weightedSourceCost (B C : Nat) (transition : policy_operator.SymbolicTransition) (count : Nat) : Nat :=
  expressionCost B (.Const .Zero) +
    Finset.sum (Finset.range count) (fun j => C + sourceDeltaCostAt B transition j + 3)

def WeightedResult (state updated : List Std.Usize) (constraint : policy_invariant.StateConstraint)
    (transition : policy_operator.SymbolicTransition) (hwf : TransitionWF transition)
    (C count : Nat) (expression : Expression) : Prop :=
  Represents expression (weightedIncrement state updated constraint transition hwf count) ∧
    ∀ B, expressionCost B expression ≤ weightedSourceCost B C transition count

theorem weighted_zero (state updated : List Std.Usize) (constraint : policy_invariant.StateConstraint)
    (transition : policy_operator.SymbolicTransition) (hwf : TransitionWF transition) (C : Nat) :
    WeightedResult state updated constraint transition hwf C 0 (.Const .Zero) := by
  refine ⟨⟨by trivial, ?_⟩, ?_⟩
  · intro env
    simp [weightedIncrement, absScalarExpr, SemArb.World.ScalarExpr.eval, absQ]
  · intro B
    simp [weightedSourceCost]

theorem weighted_extend (dimension : Std.Usize) (state : Slice Std.Usize) (updated : List Std.Usize)
    (constraint : policy_invariant.StateConstraint) (transition : policy_operator.SymbolicTransition)
    (hwf : TransitionWF transition) (increments : alloc.vec.Vec policy_invariant.StateIncrement)
    (C count : Nat) (hc : count < increments.val.length)
    (hincrements : IncrementsThrough dimension updated transition hwf updated.length increments)
    (hstate : StatePrefix dimension state state.val.length)
    (hshape : constraint.coefficients.val.length = state.val.length)
    (hcoefficients : SliceWF (alloc.vec.Vec.deref constraint.coefficients) C)
    (position : Std.Usize) (hp : position.val < state.val.length)
    (hposition : state.val.getD position.val 0#usize = (increments.val[count]'hc).coordinate)
    (before : Expression) (hbefore : WeightedResult state.val updated constraint transition hwf C count before) :
    WeightedResult state.val updated constraint transition hwf C (count + 1)
      (.Add before (.Mul (.Const (constraint.coefficients.val[position.val]'(by omega)))
        (increments.val[count]'hc).delta)) := by
  have hpq : position.val < constraint.coefficients.val.length := by omega
  let coefficient := constraint.coefficients.val[position.val]'hpq
  obtain ⟨hpath, hcoordinate, hopening, hdelta, hdimension⟩ := hincrements.2 count hc
  have hq := hcoefficients coefficient (by simp [coefficient, alloc.vec.Vec.deref])
  have hcoefficient : coefficientAt constraint position.val = absQ coefficient := by
    unfold coefficientAt
    rw [List.getD_eq_getElem _ _ hpq]
  have hcoordValue : coordinateCoefficient state.val (coefficientAt constraint) (updated.getD count 0#usize) =
      absQ coefficient := by
    rw [← hcoordinate, coordinateCoefficient_position dimension state (coefficientAt constraint)
      _ hstate position.val hp hposition, hcoefficient]
  have hd : Represents (increments.val[count]'hc).delta (nativeIncrementAt transition hwf count) :=
    represents_congr _ _ _ hdelta.1 (by intro env; simp [nativeIncrementAt, hpath])
  refine ⟨represents_congr _ _ _
    (represents_add _ _ _ _ hbefore.1 (represents_scaled coefficient _ _ hq.1 hd)) ?_, ?_⟩
  · intro env
    simp only [weightedIncrement, Finset.sum_range_succ, hcoordValue]
  · intro B
    have hbeforeCost := hbefore.2 B
    have hdeltaCost := hdelta.2 B
    have hqCost := hq.2
    dsimp only [coefficient] at hqCost
    simp only [expressionCost]
    simp only [weightedSourceCost, Finset.sum_range_succ, sourceDeltaCostAt, dite_eq_left hpath] at *
    omega

theorem transition_increment_spec (dimension : Std.Usize) (state : Slice Std.Usize) (updated : List Std.Usize)
    (constraint : policy_invariant.StateConstraint) (transition : policy_operator.SymbolicTransition)
    (hwf : TransitionWF transition) (update : policy_invariant.EventUpdate) (C : Nat)
    (hincrements : IncrementsThrough dimension updated transition hwf updated.length update.increments)
    (hstate : StatePrefix dimension state state.val.length)
    (hshape : constraint.coefficients.val.length = state.val.length)
    (hcoefficients : SliceWF (alloc.vec.Vec.deref constraint.coefficients) C)
    (hslen : state.val.length < Usize.max) (hulen : updated.length < Usize.max) :
    policy_invariant.transition_constraint_loop state constraint.coefficients update (.Const .Zero) 0#usize true
      ⦃ result => result.1 = update.substitution ∧ (result.2.2 = true →
        WeightedResult state.val updated constraint transition hwf C updated.length result.2.1) ⦄ := by
  unfold policy_invariant.transition_constraint_loop
  apply loop.spec_decr_nat
    (measure := fun s : Expression × Std.Usize × Bool => update.increments.val.length - s.2.1.val)
    (inv := fun s : Expression × Std.Usize × Bool => s.2.1.val ≤ update.increments.val.length ∧
      (s.2.2 = true → WeightedResult state.val updated constraint transition hwf C s.2.1.val s.1))
  · rintro ⟨increment, i, valid⟩ ⟨hile, hincrement⟩
    dsimp only at *
    unfold policy_invariant.transition_constraint_loop.body
    by_cases hlt : i < alloc.vec.Vec.len update.increments
    · rw [ite_eq_left hlt]
      have hi : i.val < update.increments.val.length := by simpa [alloc.vec.Vec.len] using hlt
      have hl : update.increments.val.length < Usize.max := by rw [hincrements.1]; exact hulen
      cases valid with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        rw [alloc.vec.Vec.index_slice_index,
          eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec update.increments i hi)]
        simp only [ok_bind]
        apply WP.spec_bind (index_position_spec state (update.increments.val[i.val]'hi).coordinate hslen)
        intro position hposition
        cases position with
        | None =>
          simp only [ok_bind]
          apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
          intro i1 hi1
          have hi1v : i1.val = i.val + 1 := by simpa using hi1
          rw [spec_ok]
          dsimp only
          exact ⟨⟨by omega, by simp⟩, by omega⟩
        | Some position =>
          simp only
          have hp : position.val < constraint.coefficients.val.length := by have := hposition.1; omega
          rw [alloc.vec.Vec.index_slice_index,
            eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec constraint.coefficients position hp)]
          simp only [ok_bind, scaled_eq, add_expression_eq]
          apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
          intro i1 hi1
          have hi1v : i1.val = i.val + 1 := by simpa using hi1
          rw [spec_ok]
          dsimp only
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          intro _
          simpa only [hi1v] using weighted_extend dimension state updated constraint transition hwf update.increments
            C i.val hi hincrements hstate hshape hcoefficients position hposition.1 hposition.2
            increment (hincrement rfl)
    · rw [ite_eq_right hlt, spec_ok]
      have hend : i.val = updated.length := by
        have : ¬i.val < update.increments.val.length := by simpa [alloc.vec.Vec.len] using hlt
        have := hincrements.1
        omega
      exact ⟨rfl, by simpa only [hend] using hincrement⟩
  · exact ⟨by simp, fun _ => weighted_zero state.val updated constraint transition hwf C⟩

def TransitionConstraintResult (dimension : Std.Usize) (state updated : Slice Std.Usize)
    (transition : policy_operator.SymbolicTransition) (hwf : TransitionWF transition)
    (original : policy_invariant.StateConstraint) (C : Nat) : opt.Opt policy_invariant.StateConstraint → Prop
  | .None => True
  | .Some output => StatePrefix dimension state state.val.length ∧
      output.coefficients = original.coefficients ∧ ConstraintResources output C ∧
      (∀ env, constraintValue state.val output env =
        constraintValue state.val original (nativeNext updated.val transition hwf updated.val.length env)) ∧
      ∀ B, expressionCost B output.remainder ≤
        expressionCost (updateSourceCost B transition updated.val.length) original.remainder +
          weightedSourceCost B C transition updated.val.length + 1

/-- The extracted pullback equals the original constraint evaluated at the original
event's successor. Linear and nonlinear occurrences share that same simultaneous update. -/
theorem transition_constraint_spec (dimension : Std.Usize) (state updated : Slice Std.Usize)
    (transition : policy_operator.SymbolicTransition) (hwf : TransitionWF transition)
    (constraint : policy_invariant.StateConstraint) (C : Nat) (hconstraint : ConstraintResources constraint C)
    (hdim : dimension.val < Usize.max) (hslen : state.val.length < Usize.max)
    (hulen : updated.val.length < Usize.max)
    (hpaths : ∀ path ∈ transition.coordinates.val, path.postings.val.length < Usize.max) :
    policy_invariant.transition_constraint dimension state updated transition constraint ⦃ result =>
      TransitionConstraintResult dimension state updated transition hwf constraint C result ⦄ := by
  unfold policy_invariant.transition_constraint
  by_cases hbad : alloc.vec.Vec.len constraint.coefficients != Slice.len state
  · simp [hbad, TransitionConstraintResult]
  · rw [ite_eq_right hbad]
    have hshape : constraint.coefficients.val.length = state.val.length := by
      simpa [alloc.vec.Vec.len, Slice.len] using hbad
    apply WP.spec_bind (state_indices_valid_spec dimension state hslen)
    intro validState hvalidState
    cases validState with
    | false => simp [TransitionConstraintResult]
    | true =>
      simp only [↓reduceIte]
      apply WP.spec_bind (event_update_spec dimension updated transition hwf hdim hulen hpaths)
      intro update hupdate
      cases update with
      | None => simp [TransitionConstraintResult]
      | Some update =>
        simp only [num.Q.zero, constant_expression_eq, ok_bind]
        have hsubstitution := hupdate.2.2.1
        have hincrements := hupdate.2.2.2
        apply WP.spec_bind (transition_increment_spec dimension state updated.val constraint transition hwf update C
          hincrements (hvalidState.mp rfl) hshape hconstraint.1 hslen hulen)
        rintro ⟨substitution, increment, valid⟩ hincrement
        cases valid with
        | false => simp [TransitionConstraintResult]
        | true =>
          simp only [Aeneas.Std.uncurry, ↓reduceIte]
          dsimp only at hincrement
          rw [hincrement.1, substitute_expression_eq]
          have hderef : (alloc.vec.Vec.deref update.substitution).val = update.substitution.val := by
            simp [alloc.vec.Vec.deref]
          simp only [hderef]
          cases hsub : substitute constraint.remainder update.substitution.val with
          | none => simp [lowerOption, TransitionConstraintResult]
          | some replacement =>
            simp only [lowerOption, ok_bind]
            rw [vector_clone_eq num.Q.Insts.CoreCloneClone constraint.coefficients (fun q _ => q_clone_eq q)]
            simp only [ok_bind, add_expression_eq, spec_ok, TransitionConstraintResult]
            have hinc := hincrement.2 rfl
            have hdimOriginal := substitute_in_dimension dimension constraint.remainder update.substitution.val
              replacement hsubstitution.1 hsub
            obtain ⟨hrepWF, hrepValue⟩ := substitute_semantics constraint.remainder update.substitution.val
              hconstraint.2 hsubstitution.2.1 replacement hsub
            have hrep : Represents replacement (fun env => expressionValue constraint.remainder
                (nativeNext updated.val transition hwf updated.val.length env)) := by
              refine ⟨hrepWF, ?_⟩
              intro env
              rw [hrepValue env]
              exact (expression_dimension_agree dimension constraint.remainder hconstraint.2 hdimOriginal
                (inputEnv update.substitution.val hsubstitution.2.1 env)
                (nativeNext updated.val transition hwf updated.val.length env)
                (fun coordinate hc => substitution_environment dimension updated.val transition hwf
                  updated.val.length update.substitution hsubstitution env coordinate hc)).trans
                ((expression_represents constraint.remainder hconstraint.2).2
                  (nativeNext updated.val transition hwf updated.val.length env))
            have hsum := represents_add replacement increment _ _ hrep hinc.1
            refine ⟨hvalidState.mp rfl, by trivial, ⟨hconstraint.1, hsum.1⟩, ?_, ?_⟩
            · intro env
              have hvalue := represents_value _ _ hsum env
              have hlinear := linearPrefix_nativeNext state.val updated.val (coefficientAt constraint)
                transition hwf updated.val.length env
              change expressionValue (.Add replacement increment) env +
                linearPrefix state.val (coefficientAt constraint) state.val.length env =
                expressionValue constraint.remainder (nativeNext updated.val transition hwf updated.val.length env) +
                linearPrefix state.val (coefficientAt constraint) state.val.length
                  (nativeNext updated.val transition hwf updated.val.length env)
              rw [hvalue, hlinear]
              simp only [weightedIncrement]
              ring
            · intro B
              have hsubCost := PolicySubstitution.substitute_cost constraint.remainder update.substitution.val replacement B
                (updateSourceCost B transition updated.val.length)
                (fun expression hmember => le_trans (hsubstitution.2.2.2 B expression hmember) (Nat.le_succ _)) hsub
              have hincCost := hinc.2 B
              simp only [expressionCost]
              omega

end SemArb.Realization.PolicyTransition
