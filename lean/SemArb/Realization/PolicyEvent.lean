import SemArb.Realization.PolicySubstitution
import SemArb.Realization.StructuralEquality

/-! An event is one simultaneous update of the original joint source environment.
Every posting is evaluated in that environment; untouched coordinates keep their value. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace SemArb.Realization.PolicyEvent

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.PolicyOperator
open SemArb.Realization.PolicyInvariant
open scoped BigOperators

def ExpressionInDimension (dimension : Std.Usize) : Expression → Prop
  | .Const _ => True
  | .Input i => i < dimension
  | .Neg a | .Round _ _ a => ExpressionInDimension dimension a
  | .Add a b | .Mul a b | .Least a b | .Greatest a b =>
      ExpressionInDimension dimension a ∧ ExpressionInDimension dimension b
  | .DivOr a b o => ExpressionInDimension dimension a ∧
      ExpressionInDimension dimension b ∧ ExpressionInDimension dimension o
  | .IfLe a b y n => ExpressionInDimension dimension a ∧
      ExpressionInDimension dimension b ∧ ExpressionInDimension dimension y ∧ ExpressionInDimension dimension n

theorem expression_in_dimension_spec (expression : Expression) (dimension : Std.Usize) :
    policy_invariant.expression_in_dimension expression dimension ⦃ valid =>
      valid = true ↔ ExpressionInDimension dimension expression ⦄ := by
  induction expression with
  | Const q => simp [policy_invariant.expression_in_dimension, ExpressionInDimension]
  | Input i => simp [policy_invariant.expression_in_dimension, ExpressionInDimension]
  | Neg a ih | Round mode quantum a ih =>
    simpa only [policy_invariant.expression_in_dimension, ExpressionInDimension] using ih
  | Add a b iha ihb | Mul a b iha ihb | Least a b iha ihb | Greatest a b iha ihb =>
    rw [policy_invariant.expression_in_dimension]
    apply WP.spec_bind iha
    intro valid hvalid
    cases valid with
    | false => simp_all [ExpressionInDimension]
    | true => simpa [ExpressionInDimension, hvalid.mp rfl] using ihb
  | DivOr a b o iha ihb iho =>
    rw [policy_invariant.expression_in_dimension]
    apply WP.spec_bind iha
    intro validA hA
    cases validA with
    | false => simp_all [ExpressionInDimension]
    | true =>
      simp only [↓reduceIte]
      apply WP.spec_bind ihb
      intro validB hB
      cases validB with
      | false => simp_all [ExpressionInDimension]
      | true => simpa [ExpressionInDimension, hA.mp rfl, hB.mp rfl] using iho
  | IfLe a b y n iha ihb ihy ihn =>
    rw [policy_invariant.expression_in_dimension]
    apply WP.spec_bind iha
    intro validA hA
    cases validA with
    | false => simp_all [ExpressionInDimension]
    | true =>
      simp only [↓reduceIte]
      apply WP.spec_bind ihb
      intro validB hB
      cases validB with
      | false => simp_all [ExpressionInDimension]
      | true =>
        simp only [↓reduceIte]
        apply WP.spec_bind ihy
        intro validY hY
        cases validY with
        | false => simp_all [ExpressionInDimension]
        | true => simpa [ExpressionInDimension, hA.mp rfl, hB.mp rfl, hY.mp rfl] using ihn

theorem state_expression_in_dimension (dimension : Std.Usize) (state : List Std.Usize)
    (expression : Expression) (hs : StateExpression state expression)
    (hbounded : ∀ coordinate ∈ state, coordinate < dimension) : ExpressionInDimension dimension expression := by
  induction expression with
  | Const q => trivial
  | Input i => exact hbounded i hs
  | Neg a ih | Round mode quantum a ih => exact ih hs
  | Add a b iha ihb | Mul a b iha ihb | Least a b iha ihb | Greatest a b iha ihb =>
    exact ⟨iha hs.1, ihb hs.2⟩
  | DivOr a b o iha ihb iho => exact ⟨iha hs.1, ihb hs.2.1, iho hs.2.2⟩
  | IfLe a b y n iha ihb ihy ihn => exact ⟨iha hs.1, ihb hs.2.1, ihy hs.2.2.1, ihn hs.2.2.2⟩

theorem expression_dimension_agree (dimension : Std.Usize) (expression : Expression)
    (hwf : ScalarExprWF expression) (hd : ExpressionInDimension dimension expression)
    (left right : Std.Usize → ℚ) (hagree : ∀ i, i < dimension → left i = right i) :
    (absScalarExpr id expression hwf).eval left = (absScalarExpr id expression hwf).eval right := by
  induction expression with
  | Const q => rfl
  | Input i => exact hagree i hd
  | Add a b iha ihb | Mul a b iha ihb | Least a b iha ihb | Greatest a b iha ihb =>
    simp only [absScalarExpr, SemArb.World.ScalarExpr.eval, iha hwf.1 hd.1, ihb hwf.2 hd.2]
  | Neg a ih => simp only [absScalarExpr, SemArb.World.ScalarExpr.eval, ih hwf hd]
  | DivOr a b o iha ihb iho =>
    simp only [absScalarExpr, SemArb.World.ScalarExpr.eval,
      iha hwf.1 hd.1, ihb hwf.2.1 hd.2.1, iho hwf.2.2 hd.2.2]
  | IfLe a b y n iha ihb ihy ihn =>
    simp only [absScalarExpr, SemArb.World.ScalarExpr.eval,
      iha hwf.1 hd.1, ihb hwf.2.1 hd.2.1, ihy hwf.2.2.1 hd.2.2.1, ihn hwf.2.2.2 hd.2.2.2]
  | Round mode quantum a ih =>
    simp only [absScalarExpr, SemArb.World.ScalarExpr.eval, ih hwf.2 hd]

/-- A successful structural substitution has encountered every input of the original
expression, including all conditional arms. -/
theorem substitute_in_dimension (dimension : Std.Usize) (expression : Expression)
    (inputs : List Expression) (output : Expression) (hlen : inputs.length = dimension.val)
    (hsub : substitute expression inputs = some output) : ExpressionInDimension dimension expression := by
  induction expression generalizing output with
  | Const q => trivial
  | Input index =>
    by_cases hi : index.val < inputs.length
    · simpa [ExpressionInDimension, hlen] using hi
    · simp [substitute, List.getElem?_eq_none (Nat.le_of_not_gt hi)] at hsub
  | Add a b iha ihb | Mul a b iha ihb | Least a b iha ihb | Greatest a b iha ihb =>
    simp only [substitute, Option.bind_eq_some_iff, Option.some.injEq] at hsub
    rcases hsub with ⟨va, hva, vb, hvb, rfl⟩
    exact ⟨iha va hva, ihb vb hvb⟩
  | Neg a ih | Round mode quantum a ih =>
    simp only [substitute, Option.bind_eq_some_iff, Option.some.injEq] at hsub
    rcases hsub with ⟨va, hva, rfl⟩
    exact ih va hva
  | DivOr a b o iha ihb iho =>
    simp only [substitute, Option.bind_eq_some_iff, Option.some.injEq] at hsub
    rcases hsub with ⟨va, hva, vb, hvb, vo, hvo, rfl⟩
    exact ⟨iha va hva, ihb vb hvb, iho vo hvo⟩
  | IfLe a b y n iha ihb ihy ihn =>
    simp only [substitute, Option.bind_eq_some_iff, Option.some.injEq] at hsub
    rcases hsub with ⟨va, hva, vb, hvb, vy, hvy, vn, hvn, rfl⟩
    exact ⟨iha va hva, ihb vb hvb, ihy vy hvy, ihn vn hvn⟩

def nativeIncrement (path : policy_operator.SymbolicPath) (hwf : PathWF path)
    (count : Nat) (env : Std.Usize → ℚ) : ℚ :=
  ∑ j ∈ Finset.range count, postingValueAt path hwf j env

def nativeIncrementAt (transition : policy_operator.SymbolicTransition) (hwf : TransitionWF transition)
    (j : Nat) (env : Std.Usize → ℚ) : ℚ :=
  if hj : j < transition.coordinates.val.length then
    let path := transition.coordinates.val[j]'hj
    nativeIncrement path (hwf _ (List.getElem_mem hj)) path.postings.val.length env
  else 0

def nativeNext (updated : List Std.Usize) (transition : policy_operator.SymbolicTransition)
    (hwf : TransitionWF transition) (count : Nat) (env : Std.Usize → ℚ) (coordinate : Std.Usize) : ℚ :=
  env coordinate + ∑ j ∈ Finset.range count,
    if updated.getD j 0#usize = coordinate then nativeIncrementAt transition hwf j env else 0

theorem nativeNext_zero (updated : List Std.Usize) (transition : policy_operator.SymbolicTransition)
    (hwf : TransitionWF transition) (env : Std.Usize → ℚ) (coordinate : Std.Usize) :
    nativeNext updated transition hwf 0 env coordinate = env coordinate := by
  simp [nativeNext]

theorem nativeNext_succ (updated : List Std.Usize) (transition : policy_operator.SymbolicTransition)
    (hwf : TransitionWF transition) (count : Nat) (env : Std.Usize → ℚ) (coordinate : Std.Usize) :
    nativeNext updated transition hwf (count + 1) env coordinate =
      nativeNext updated transition hwf count env coordinate +
        if updated.getD count 0#usize = coordinate then nativeIncrementAt transition hwf count env else 0 := by
  simp [nativeNext, Finset.sum_range_succ, add_assoc]

theorem nativeNext_before (dimension : Std.Usize) (updated : Slice Std.Usize)
    (transition : policy_operator.SymbolicTransition) (hwf : TransitionWF transition)
    (hs : StatePrefix dimension updated updated.val.length) (count : Nat)
    (hc : count < updated.val.length) (env : Std.Usize → ℚ) :
    nativeNext updated.val transition hwf count env (updated.val.getD count 0#usize) =
      env (updated.val.getD count 0#usize) := by
  unfold nativeNext
  have hzero : (∑ j ∈ Finset.range count,
      if updated.val.getD j 0#usize = updated.val.getD count 0#usize then
        nativeIncrementAt transition hwf j env else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    exact ite_eq_right (Ne.symm ((hs count hc).2 j (Finset.mem_range.mp hj)))
  rw [hzero, add_zero]

theorem nativeNext_frame (updated : List Std.Usize) (transition : policy_operator.SymbolicTransition)
    (hwf : TransitionWF transition) (count : Nat) (hc : count ≤ updated.length)
    (coordinate : Std.Usize) (hcoordinate : coordinate ∉ updated)
    (env : Std.Usize → ℚ) : nativeNext updated transition hwf count env coordinate = env coordinate := by
  unfold nativeNext
  have hzero : (∑ j ∈ Finset.range count,
      if updated.getD j 0#usize = coordinate then nativeIncrementAt transition hwf j env else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hjl : j < updated.length := lt_of_lt_of_le (Finset.mem_range.mp hj) hc
    apply ite_eq_right
    intro heq
    rw [List.getD_eq_getElem _ _ hjl] at heq
    exact hcoordinate (heq ▸ List.getElem_mem hjl)
  rw [hzero, add_zero]

theorem nativeNext_selected (dimension : Std.Usize) (updated : Slice Std.Usize)
    (transition : policy_operator.SymbolicTransition) (hwf : TransitionWF transition)
    (hs : StatePrefix dimension updated updated.val.length) (count : Nat)
    (hc : count ≤ updated.val.length) (j : Nat) (hj : j < count) (env : Std.Usize → ℚ) :
    nativeNext updated.val transition hwf count env (updated.val.getD j 0#usize) =
      env (updated.val.getD j 0#usize) + nativeIncrementAt transition hwf j env := by
  unfold nativeNext
  congr 1
  rw [Finset.sum_eq_single j]
  · simp
  · intro k hk hkj
    have hklt : k < count := Finset.mem_range.mp hk
    apply ite_eq_right
    by_cases horder : k < j
    · exact Ne.symm ((hs j (by omega)).2 k horder)
    · exact (hs k (by omega)).2 j (by omega)
  · simp [Finset.mem_range.mpr hj]

theorem nativeIncrement_succ (path : policy_operator.SymbolicPath) (hwf : PathWF path)
    (count : Nat) (hc : count < path.postings.val.length) (env : Std.Usize → ℚ) :
    nativeIncrement path hwf (count + 1) env = nativeIncrement path hwf count env +
      postingValue (path.postings.val[count]'hc) (hwf.2 _ (List.getElem_mem hc)) env := by
  simp [nativeIncrement, Finset.sum_range_succ, postingValueAt, hc]

theorem nativeIncrement_original (path : policy_operator.SymbolicPath) (hwf : PathWF path)
    (coordinate : Std.Usize) (hopening : path.opening = .Input coordinate)
    (env : Std.Usize → ℚ) :
    env coordinate + nativeIncrement path hwf path.postings.val.length env =
      prefixValue path hwf path.postings.val.length env := by
  have hopen : (absScalarExpr id path.opening hwf.1).eval env = env coordinate := by
    rw [(expression_represents path.opening hwf.1).2 env]
    simp [hopening, expressionValue, ScalarExprWF, absScalarExpr, SemArb.World.ScalarExpr.eval]
  simp only [prefixValue, nativeIncrement, hopen]

def coordinateCoefficient (state : List Std.Usize) (coefficients : Nat → ℚ)
    (coordinate : Std.Usize) : ℚ :=
  ∑ j ∈ Finset.range state.length, if state.getD j 0#usize = coordinate then coefficients j else 0

theorem coordinateCoefficient_position (dimension : Std.Usize) (state : Slice Std.Usize)
    (coefficients : Nat → ℚ) (coordinate : Std.Usize)
    (hs : StatePrefix dimension state state.val.length) (position : Nat)
    (hp : position < state.val.length) (hc : state.val.getD position 0#usize = coordinate) :
    coordinateCoefficient state.val coefficients coordinate = coefficients position := by
  unfold coordinateCoefficient
  rw [Finset.sum_eq_single position]
  · rw [ite_eq_left hc]
  · intro j hj hjp
    have hjl : j < state.val.length := Finset.mem_range.mp hj
    apply ite_eq_right
    intro heq
    have heq' : state.val.getD j 0#usize = state.val.getD position 0#usize := heq.trans hc.symm
    by_cases hjbefore : j < position
    · exact (hs position hp).2 j hjbefore heq'.symm
    · exact (hs j hjl).2 position (by omega) heq'
  · simp [Finset.mem_range.mpr hp]

/-- Reweighting the same original increments is ordinary linear algebra; it introduces
neither independently chosen successors nor a product law over source outcomes. -/
theorem linearPrefix_nativeNext (state updated : List Std.Usize) (coefficients : Nat → ℚ)
    (transition : policy_operator.SymbolicTransition) (hwf : TransitionWF transition)
    (count : Nat) (env : Std.Usize → ℚ) :
    linearPrefix state coefficients state.length (nativeNext updated transition hwf count env) =
      linearPrefix state coefficients state.length env +
        ∑ j ∈ Finset.range count,
          coordinateCoefficient state coefficients (updated.getD j 0#usize) * nativeIncrementAt transition hwf j env := by
  simp only [linearPrefix, nativeNext, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [coordinateCoefficient, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases heq : updated.getD j 0#usize = state.getD k 0#usize
  · rw [ite_eq_left heq, ite_eq_left heq.symm]
  · rw [ite_eq_right heq, ite_eq_right (Ne.symm heq)]
    simp

end SemArb.Realization.PolicyEvent
