import SemArb.Realization.PolicyInvariantBase

/-! Exact separation of the linear state part of an original source expression. The
nonlinear remainder is retained as syntax; this is an identity on every valuation. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace SemArb.Realization.PolicyState

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.PolicyOperator
open SemArb.Realization.LinearKernel SemArb.Realization.GrowthLinear
open SemArb.Realization.PolicyInvariant
open scoped BigOperators

private theorem bind_pair {A B C : Type} {command : Result (A × B)}
    {next : A → B → Result C} {before : A × B → Prop} {after : C → Prop}
    (hcommand : command ⦃ before ⦄) (hnext : ∀ a b, before (a, b) → next a b ⦃ after ⦄) :
    (do let (a, b) ← command; next a b) ⦃ after ⦄ :=
  WP.spec_bind hcommand (fun ⟨a, b⟩ hab => hnext a b hab)

private theorem bind_triple {A B C D : Type} {command : Result (A × B × C)}
    {next : A → B → C → Result D} {before : A × B × C → Prop} {after : D → Prop}
    (hcommand : command ⦃ before ⦄) (hnext : ∀ a b c, before (a, b, c) → next a b c ⦃ after ⦄) :
    (do let (a, b, c) ← command; next a b c) ⦃ after ⦄ :=
  WP.spec_bind hcommand (fun ⟨a, b, c⟩ habc => hnext a b c habc)

def FormRep (state : List Std.Usize) (value : (Std.Usize → ℚ) → ℚ)
    (B : Nat) (form : policy_invariant.StateConstraint) : Prop :=
  form.coefficients.val.length = state.length ∧
  ConstraintResources form B ∧
  ∀ env, constraintValue state form env = value env

theorem formRep_mono (state : List Std.Usize) (value : (Std.Usize → ℚ) → ℚ)
    (A B : Nat) (form : policy_invariant.StateConstraint)
    (h : FormRep state value A form) (hab : A ≤ B) : FormRep state value B form := by
  refine ⟨h.1, ⟨?_, h.2.1.2⟩, h.2.2⟩
  intro q hq
  exact ⟨(h.2.1.1 q hq).1, le_trans (h.2.1.1 q hq).2 hab⟩

theorem form_vector (state : List Std.Usize) (value : (Std.Usize → ℚ) → ℚ)
    (B : Nat) (form : policy_invariant.StateConstraint) (h : FormRep state value B form) :
    VectorResult form.coefficients state.length (coefficientAt form) B := by
  exact ⟨h.1, h.2.1.1, fun _ _ => rfl⟩

theorem opaque_loop_spec (state : Slice Std.Usize) (hlen : state.val.length < Usize.max) :
    policy_state.opaque_form_loop state (alloc.vec.Vec.new num.Q) 0#usize ⦃ values =>
      VectorResult values state.val.length (fun _ => 0) 0 ⦄ := by
  unfold policy_state.opaque_form_loop
  apply loop.spec_decr_nat
    (measure := fun st : alloc.vec.Vec num.Q × Std.Usize => state.val.length - st.2.val)
    (inv := fun st : alloc.vec.Vec num.Q × Std.Usize =>
      st.2.val ≤ state.val.length ∧ VectorResult st.1 st.2.val (fun _ => 0) 0)
  · rintro ⟨values, index⟩ ⟨hile, hvalues⟩
    dsimp only at *
    unfold policy_state.opaque_form_loop.body
    by_cases hlt : index < Slice.len state
    · rw [ite_eq_left hlt]
      have hi : index.val < state.val.length := by simpa [Slice.len] using hlt
      apply WP.spec_bind q_zero_spec
      intro zero ⟨hz, hzw, hzl⟩
      have hvlen := hvalues.1
      apply WP.spec_bind (alloc.vec.Vec.push_spec values zero (by omega))
      intro next hn
      apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
      intro j hj
      have hjv : j.val = index.val + 1 := by simpa using hj
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [hjv]
      exact vectorResult_append values next zero index.val 0 _ hvalues hn hzw (by omega) hz
    · rw [ite_eq_right hlt, spec_ok]
      have hi : index.val = state.val.length := by
        have : ¬ index.val < state.val.length := by simpa [Slice.len] using hlt
        omega
      simpa only [hi] using hvalues
  · exact ⟨by simp, vectorResult_empty _ _⟩

theorem opaque_form_spec (state : Slice Std.Usize) (expression : Expression)
    (hlen : state.val.length < Usize.max) (he : ScalarExprWF expression) :
    policy_state.opaque_form state expression ⦃ form =>
      FormRep state.val (expressionValue expression) 0 form ⦄ := by
  unfold policy_state.opaque_form
  apply WP.spec_bind (opaque_loop_spec state hlen)
  intro coefficients hc
  simp only [expression_clone_eq, ok_bind, spec_ok]
  refine ⟨hc.1, ⟨hc.2.1, he⟩, ?_⟩
  intro env
  rw [constraint_value state.val ⟨coefficients, expression⟩ (fun _ => 0)
    (expressionValue expression) 0 hc ⟨he, fun _ => by simp [expressionValue, he]⟩ env]
  simp [linearPrefix]

theorem scale_loop_spec (coefficient : num.Q) (form : policy_invariant.StateConstraint)
    (n A B : Nat) (f : Nat → ℚ)
    (hc : QWF coefficient) (hcs : qLimbs coefficient ≤ B)
    (hf : VectorResult form.coefficients n f A) (hlen : n < Usize.max)
    (hcap : 2 * (A + B) + 4 < Usize.max) :
    policy_state.scale_form_loop coefficient form (alloc.vec.Vec.new num.Q) 0#usize ⦃ result =>
      result.1 = form.remainder ∧
      VectorResult result.2 n (fun j => absQ coefficient * f j) (A + B) ⦄ := by
  unfold policy_state.scale_form_loop
  apply loop.spec_decr_nat
    (measure := fun st : alloc.vec.Vec num.Q × Std.Usize => n - st.2.val)
    (inv := fun st : alloc.vec.Vec num.Q × Std.Usize => st.2.val ≤ n ∧
      VectorResult st.1 st.2.val (fun j => absQ coefficient * f j) (A + B))
  · rintro ⟨values, i⟩ ⟨hile, hvalues⟩
    dsimp only at *
    unfold policy_state.scale_form_loop.body
    by_cases hlt : i < alloc.vec.Vec.len form.coefficients
    · rw [ite_eq_left hlt]
      have hi : i.val < n := by simpa [alloc.vec.Vec.len, hf.1] using hlt
      have hif : i.val < form.coefficients.val.length := by rw [hf.1]; exact hi
      simp only [alloc.vec.Vec.index_slice_index]
      rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec form.coefficients i hif)]
      simp only [ok_bind]
      have hq := hf.2.1 (form.coefficients.val[i.val]'hif) (by simp [alloc.vec.Vec.deref])
      apply WP.spec_bind (q_mul_spec coefficient _ hc hq.1 (by have := hq.2; omega))
      intro q ⟨hqv, hqw, hqs⟩
      have hvlen := hvalues.1
      apply WP.spec_bind (alloc.vec.Vec.push_spec values q (by omega))
      intro next hn
      apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
      intro j hj
      have hjv : j.val = i.val + 1 := by simpa using hj
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [hjv]
      apply vectorResult_append values next q i.val (A + B) _ hvalues hn hqw
      · have := hq.2; omega
      · rw [hqv, ← List.getD_eq_getElem _ _ hif, hf.2.2 i.val hi]
    · rw [ite_eq_right hlt, spec_ok]
      have hi : i.val = n := by
        have : ¬i.val < n := by simpa [alloc.vec.Vec.len, hf.1] using hlt
        omega
      exact ⟨rfl, by simpa only [hi] using hvalues⟩
  · exact ⟨by simp, vectorResult_empty _ _⟩

theorem scale_form_spec (state : List Std.Usize) (coefficient : num.Q)
    (form : policy_invariant.StateConstraint) (value : (Std.Usize → ℚ) → ℚ)
    (A B : Nat) (hc : QWF coefficient) (hcs : qLimbs coefficient ≤ B)
    (hf : FormRep state value A form) (hlen : state.length < Usize.max)
    (hcap : 2 * (A + B) + 4 < Usize.max) :
    policy_state.scale_form coefficient form ⦃ result =>
      FormRep state (fun env => absQ coefficient * value env) (A + B) result ⦄ := by
  unfold policy_state.scale_form
  apply bind_pair (scale_loop_spec coefficient form state.length A B _ hc hcs
    (form_vector state value A form hf) hlen hcap)
  rintro remainder coefficients ⟨rfl, hcoeff⟩
  simp only [constant_expression_eq, ok_bind]
  dsimp only at *
  rw [spec_ok]
  refine ⟨hcoeff.1, ⟨hcoeff.2.1, hc, hf.2.1.2⟩, ?_⟩
  intro env
  have hr := represents_scaled coefficient form.remainder (expressionValue form.remainder)
    hc ⟨hf.2.1.2, fun _ => by simp [expressionValue, hf.2.1.2]⟩
  rw [constraint_value state _ _ _ (A + B) hcoeff hr env]
  have hl : linearPrefix state (fun j => absQ coefficient * coefficientAt form j)
      state.length env = absQ coefficient * linearPrefix state (coefficientAt form)
        state.length env := by simp [linearPrefix, Finset.mul_sum, mul_assoc]
  rw [hl, ← mul_add, ← constraintValue, hf.2.2 env]

theorem add_loop_spec (left right : policy_invariant.StateConstraint)
    (n A B : Nat) (f g : Nat → ℚ)
    (hl : VectorResult left.coefficients n f A)
    (hr : VectorResult right.coefficients n g B) (hlen : n < Usize.max)
    (hcap : 2 * (A + B) + 4 < Usize.max) :
    policy_state.add_forms_loop left right (alloc.vec.Vec.new num.Q) 0#usize ⦃ result =>
      result.1 = left.remainder ∧ result.2.1 = right ∧
      VectorResult result.2.2 n (fun j => f j + g j) (A + B + 1) ⦄ := by
  unfold policy_state.add_forms_loop
  apply loop.spec_decr_nat
    (measure := fun st : alloc.vec.Vec num.Q × Std.Usize => n - st.2.val)
    (inv := fun st : alloc.vec.Vec num.Q × Std.Usize => st.2.val ≤ n ∧
      VectorResult st.1 st.2.val (fun j => f j + g j) (A + B + 1))
  · rintro ⟨values, i⟩ ⟨hile, hvalues⟩
    dsimp only at *
    unfold policy_state.add_forms_loop.body
    by_cases hlt : i < alloc.vec.Vec.len left.coefficients
    · rw [ite_eq_left hlt]
      have hi : i.val < n := by simpa [alloc.vec.Vec.len, hl.1] using hlt
      have hil : i.val < left.coefficients.val.length := by rw [hl.1]; exact hi
      have hir : i.val < right.coefficients.val.length := by rw [hr.1]; exact hi
      simp only [alloc.vec.Vec.index_slice_index]
      rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec left.coefficients i hil)]
      simp only [ok_bind]
      rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec right.coefficients i hir)]
      simp only [ok_bind]
      have hql := hl.2.1 (left.coefficients.val[i.val]'hil) (by simp [alloc.vec.Vec.deref])
      have hqr := hr.2.1 (right.coefficients.val[i.val]'hir) (by simp [alloc.vec.Vec.deref])
      apply WP.spec_bind (q_add_spec _ _ hql.1 hqr.1 (by have := hql.2; have := hqr.2; omega))
      intro q ⟨hqv, hqw, hqs⟩
      have hvlen := hvalues.1
      apply WP.spec_bind (alloc.vec.Vec.push_spec values q (by omega))
      intro next hn
      apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
      intro j hj
      have hjv : j.val = i.val + 1 := by simpa using hj
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [hjv]
      apply vectorResult_append values next q i.val (A + B + 1) _ hvalues hn hqw
      · have := hql.2; have := hqr.2; omega
      · rw [hqv, ← List.getD_eq_getElem _ _ hil, ← List.getD_eq_getElem _ _ hir,
          hl.2.2 i.val hi, hr.2.2 i.val hi]
    · rw [ite_eq_right hlt, spec_ok]
      have hi : i.val = n := by
        have : ¬i.val < n := by simpa [alloc.vec.Vec.len, hl.1] using hlt
        omega
      exact ⟨rfl, rfl, by simpa only [hi] using hvalues⟩
  · exact ⟨by simp, vectorResult_empty _ _⟩

theorem add_forms_spec (state : List Std.Usize) (left right : policy_invariant.StateConstraint)
    (f g : (Std.Usize → ℚ) → ℚ) (A B : Nat)
    (hl : FormRep state f A left) (hr : FormRep state g B right)
    (hlen : state.length < Usize.max) (hcap : 2 * (A + B) + 4 < Usize.max) :
    policy_state.add_forms left right ⦃ result =>
      FormRep state (fun env => f env + g env) (A + B + 1) result ⦄ := by
  unfold policy_state.add_forms
  apply bind_triple (add_loop_spec left right state.length A B _ _
    (form_vector state f A left hl) (form_vector state g B right hr) hlen hcap)
  rintro remainder right1 coefficients ⟨rfl, rfl, hcoeff⟩
  simp only [add_expression_eq, ok_bind]
  dsimp only at *
  rw [spec_ok]
  refine ⟨hcoeff.1, ⟨hcoeff.2.1, hl.2.1.2, hr.2.1.2⟩, ?_⟩
  intro env
  have hrem : Represents (.Add left.remainder right1.remainder)
      (fun env => expressionValue left.remainder env + expressionValue right1.remainder env) := by
    refine ⟨⟨hl.2.1.2, hr.2.1.2⟩, ?_⟩
    intro env
    simp [absScalarExpr, SemArb.World.ScalarExpr.eval, expressionValue, hl.2.1.2, hr.2.1.2]
  rw [constraint_value state _ _ _ (A + B + 1) hcoeff hrem env]
  have hlinear : linearPrefix state (fun j => coefficientAt left j + coefficientAt right1 j)
      state.length env = linearPrefix state (coefficientAt left) state.length env +
      linearPrefix state (coefficientAt right1) state.length env := by
    simp [linearPrefix, add_mul, Finset.sum_add_distrib]
  rw [hlinear]
  have hvleft := hl.2.2 env
  have hvright := hr.2.2 env
  unfold constraintValue at hvleft hvright
  linarith

def vectorLinear (state : List Std.Usize) (values : alloc.vec.Vec num.Q)
    (count : Nat) (env : Std.Usize → ℚ) : ℚ :=
  linearPrefix state (fun j => absQ (values.val.getD j .Zero)) count env

theorem vectorLinear_append (state : List Std.Usize) (values next : alloc.vec.Vec num.Q)
    (q : num.Q) (n : Nat) (hv : values.val.length = n)
    (hn : next.val = values.val ++ [q]) (env : Std.Usize → ℚ) :
    vectorLinear state next (n + 1) env = vectorLinear state values n env +
      absQ q * env (state.getD n 0#usize) := by
  unfold vectorLinear
  rw [linearPrefix_succ]
  have hs : linearPrefix state (fun j => absQ (next.val.getD j .Zero)) n env =
      linearPrefix state (fun j => absQ (values.val.getD j .Zero)) n env := by
    apply Finset.sum_congr rfl
    intro j hj
    dsimp only
    rw [hn, List.getD_append _ _ _ _ (by have := Finset.mem_range.mp hj; omega)]
  rw [hs, hn, List.getD_append_right _ _ _ _ (by omega), hv]
  simp

def InputPrefix (state : List Std.Usize) (coordinate : Std.Usize) (n : Nat)
    (values : alloc.vec.Vec num.Q) (found : Bool) : Prop :=
  values.val.length = n ∧ SliceWF (alloc.vec.Vec.deref values) 1 ∧
  ∀ env, vectorLinear state values n env = if found then env coordinate else 0

theorem input_append_spec (state : List Std.Usize) (coordinate : Std.Usize)
    (n : Nat) (values : alloc.vec.Vec num.Q) (found nextFound : Bool) (q : num.Q)
    (hp : InputPrefix state coordinate n values found) (hn : n < Usize.max)
    (hq : QWF q) (hqs : qLimbs q ≤ 1)
    (hv : ∀ env : Std.Usize → ℚ, (if found then env coordinate else 0) + absQ q *
      env (state.getD n 0#usize) = if nextFound then env coordinate else 0) :
    alloc.vec.Vec.push values q ⦃ next => InputPrefix state coordinate (n + 1) next nextFound ⦄ := by
  apply spec_mono (alloc.vec.Vec.push_spec values q (by rw [hp.1]; exact hn))
  intro next hnext
  refine ⟨by simp [hnext, hp.1], ?_, ?_⟩
  · intro value hvalue
    have hm : value ∈ values.val ++ [q] := by simpa [alloc.vec.Vec.deref, hnext] using hvalue
    rcases List.mem_append.mp hm with hm | hm
    · exact hp.2.1 value (by simpa [alloc.vec.Vec.deref] using hm)
    · have heq : value = q := by simpa using hm
      subst value
      exact ⟨hq, hqs⟩
  · intro env
    rw [vectorLinear_append state values next q n hp.1 hnext env, hp.2.2 env]
    exact hv env

theorem input_loop_spec (state : Slice Std.Usize) (coordinate : Std.Usize)
    (hlen : state.val.length < Usize.max) :
    policy_state.input_form_loop state coordinate (alloc.vec.Vec.new num.Q) false 0#usize ⦃ result =>
      InputPrefix state.val coordinate state.val.length result.1 result.2 ⦄ := by
  unfold policy_state.input_form_loop
  apply loop.spec_decr_nat
    (measure := fun st : alloc.vec.Vec num.Q × Bool × Std.Usize => state.val.length - st.2.2.val)
    (inv := fun st : alloc.vec.Vec num.Q × Bool × Std.Usize =>
      st.2.2.val ≤ state.val.length ∧ InputPrefix state.val coordinate st.2.2.val st.1 st.2.1)
  · rintro ⟨values, found, i⟩ ⟨hile, hp⟩
    dsimp only at *
    unfold policy_state.input_form_loop.body
    by_cases hlt : i < Slice.len state
    · rw [ite_eq_left hlt]
      have hi : i.val < state.val.length := by simpa [Slice.len] using hlt
      have hnext (next : alloc.vec.Vec num.Q) (nextFound : Bool)
          (hnext : InputPrefix state.val coordinate (i.val + 1) next nextFound) :
          (do let j ← i + 1#usize; ok (ControlFlow.cont (next, nextFound, j)) :
            Result (ControlFlow (alloc.vec.Vec num.Q × Bool × Std.Usize)
              (alloc.vec.Vec num.Q × Bool))) ⦃ result =>
            match result with
            | .cont st =>
                (st.2.2.val ≤ state.val.length ∧ InputPrefix state.val coordinate st.2.2.val st.1 st.2.1) ∧
                state.val.length - st.2.2.val < state.val.length - i.val
            | .done result => InputPrefix state.val coordinate state.val.length result.1 result.2 ⦄ := by
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        intro j hj
        have hjv : j.val = i.val + 1 := by simpa using hj
        rw [spec_ok]
        dsimp only
        exact ⟨⟨by omega, by simpa only [hjv] using hnext⟩, by omega⟩
      apply bind_pair (before := fun result =>
        InputPrefix state.val coordinate (i.val + 1) result.1 result.2)
      · cases found with
        | true =>
          simp only [↓reduceIte]
          apply WP.spec_bind q_zero_spec
          intro zero ⟨hz, hzw, hzs⟩
          apply WP.spec_bind (input_append_spec state.val coordinate i.val values true true zero hp
            (by omega) hzw (by omega) (by intro env; simp [hz]))
          intro next hnp
          rw [spec_ok]
          exact hnp
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [eq_ok_of_spec_eq (Slice.index_usize_spec state i hi)]
          simp only [ok_bind]
          by_cases heq : state.val[i.val]'hi = coordinate
          · rw [ite_eq_left heq]
            apply WP.spec_bind q_one_spec
            intro one ⟨ho, how, hos⟩
            apply WP.spec_bind (input_append_spec state.val coordinate i.val values false true one hp
              (by omega) how (by omega) (by
                intro env
                rw [List.getD_eq_getElem _ _ hi, heq]
                simp [ho]))
            intro next hnp
            rw [spec_ok]
            exact hnp
          · rw [ite_eq_right heq]
            apply WP.spec_bind q_zero_spec
            intro zero ⟨hz, hzw, hzs⟩
            apply WP.spec_bind (input_append_spec state.val coordinate i.val values false false zero hp
              (by omega) hzw (by omega) (by intro env; simp [hz]))
            intro next hnp
            rw [spec_ok]
            exact hnp
      · intro next nextFound hnp
        apply spec_mono (hnext next nextFound hnp)
        intro result hr
        cases result <;> exact hr
    · rw [ite_eq_right hlt, spec_ok]
      have hi : i.val = state.val.length := by
        have : ¬i.val < state.val.length := by simpa [Slice.len] using hlt
        omega
      simpa only [hi] using hp
  · simp [InputPrefix, SliceWF, alloc.vec.Vec.deref, vectorLinear, linearPrefix]

theorem input_form_spec (state : Slice Std.Usize) (coordinate : Std.Usize)
    (hlen : state.val.length < Usize.max) :
    policy_state.input_form state coordinate ⦃ form =>
      FormRep state.val (fun env => env coordinate) 1 form ⦄ := by
  unfold policy_state.input_form
  apply bind_pair (input_loop_spec state coordinate hlen)
  intro coefficients found hp
  dsimp only at hp
  cases found with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
    refine ⟨hp.1, ⟨hp.2.1, trivial⟩, ?_⟩
    intro env
    have hv := hp.2.2 env
    simp only [Bool.false_eq_true, ↓reduceIte] at hv
    change expressionValue (.Input coordinate) env +
      vectorLinear state.val coefficients state.val.length env = env coordinate
    rw [hv]
    simp [expressionValue, ScalarExprWF, absScalarExpr, SemArb.World.ScalarExpr.eval]
  | true =>
    simp only [↓reduceIte]
    apply WP.spec_bind q_zero_spec
    intro zero ⟨hz, hzw, hzs⟩
    simp only [constant_expression_eq, ok_bind, spec_ok]
    refine ⟨hp.1, ⟨hp.2.1, hzw⟩, ?_⟩
    intro env
    have hv := hp.2.2 env
    simp only [↓reduceIte] at hv
    change expressionValue (.Const zero) env +
      vectorLinear state.val coefficients state.val.length env = env coordinate
    rw [hv]
    simp [expressionValue, absScalarExpr, SemArb.World.ScalarExpr.eval, hz]

def formLimbCap : Expression → Nat
  | .Const _ => 0
  | .Input _ => 1
  | .Add a b => formLimbCap a + formLimbCap b + 1
  | .Neg a => formLimbCap a + 1
  | .Mul (.Const q) b => qLimbs q + formLimbCap b
  | .Mul a (.Const q) => qLimbs q + formLimbCap a
  | .Mul _ _ | .DivOr _ _ _ | .Least _ _ | .Greatest _ _ | .IfLe _ _ _ _ | .Round _ _ _ => 0

theorem formRep_congr (state : List Std.Usize) (f g : (Std.Usize → ℚ) → ℚ)
    (B : Nat) (form : policy_invariant.StateConstraint)
    (hf : FormRep state f B form) (hfg : ∀ env, f env = g env) : FormRep state g B form := by
  exact ⟨hf.1, hf.2.1, fun env => (hf.2.2 env).trans (hfg env)⟩

private theorem scaled_source_spec (state : Slice Std.Usize) (coefficient : num.Q)
    (expression : Expression) (left : Bool) (hq : QWF coefficient) (he : ScalarExprWF expression)
    (hlen : state.val.length < Usize.max)
    (hcap : 2 * (formLimbCap expression + qLimbs coefficient) + 4 < Usize.max)
    (ih : policy_state.state_form state expression ⦃ form =>
      FormRep state.val (expressionValue expression) (formLimbCap expression) form ⦄) :
    (do let form ← policy_state.state_form state expression
        policy_state.scale_form coefficient form) ⦃ form =>
      FormRep state.val
        (expressionValue (if left then .Mul (.Const coefficient) expression else .Mul expression (.Const coefficient)))
        (qLimbs coefficient + formLimbCap expression) form ⦄ := by
  apply WP.spec_bind ih
  intro form hf
  apply spec_mono (scale_form_spec state.val coefficient form (expressionValue expression)
    (formLimbCap expression) (qLimbs coefficient) hq le_rfl hf hlen hcap)
  intro output hout
  have hs : FormRep state.val (fun env => absQ coefficient * expressionValue expression env)
      (qLimbs coefficient + formLimbCap expression) output := by
    simpa only [Nat.add_comm] using hout
  refine formRep_congr state.val _ _ _ output hs ?_
  intro env
  cases left <;> simp [expressionValue, ScalarExprWF, he, hq, absScalarExpr,
    SemArb.World.ScalarExpr.eval, mul_comm]

private def constantArg : Expression → Option num.Q
  | .Const q => some q
  | _ => none

private theorem constantArg_some (expression : Expression) (q : num.Q)
    (h : constantArg expression = some q) : expression = .Const q := by
  cases expression <;> simp_all [constantArg]

private theorem mul_cap_eq (a b : Expression) :
    formLimbCap (.Mul a b) = match constantArg a with
      | some q => qLimbs q + formLimbCap b
      | none => match constantArg b with
        | some q => qLimbs q + formLimbCap a
        | none => 0 := by
  cases a <;> cases b <;> rfl

private theorem mul_command_eq (state : Slice Std.Usize) (a b : Expression) :
    policy_state.state_form state (.Mul a b) = match constantArg a with
      | some q => do let form ← policy_state.state_form state b
                     policy_state.scale_form q form
      | none => match constantArg b with
        | some q => do let form ← policy_state.state_form state a
                       policy_state.scale_form q form
        | none => policy_state.opaque_form state (.Mul a b) := by
  cases a <;> cases b <;> simp only [policy_state.state_form, constantArg]

/-- The actual source expression is separated exactly, including every nonlinear branch,
rounding operation and repeated input. The only bounds are machine storage and index lengths. -/
theorem state_form_spec (state : Slice Std.Usize) (expression : Expression)
    (he : ScalarExprWF expression) (hlen : state.val.length < Usize.max)
    (hcap : 2 * (formLimbCap expression + 1) + 4 < Usize.max) :
    policy_state.state_form state expression ⦃ form =>
      FormRep state.val (expressionValue expression) (formLimbCap expression) form ⦄ := by
  induction expression with
  | Const q =>
    simpa only [policy_state.state_form, formLimbCap] using opaque_form_spec state (.Const q) hlen he
  | Input i =>
    simp only [policy_state.state_form, formLimbCap]
    apply spec_mono (input_form_spec state i hlen)
    intro form hf
    refine formRep_congr state.val _ _ _ form hf ?_
    intro env
    simp [expressionValue, ScalarExprWF, absScalarExpr, SemArb.World.ScalarExpr.eval]
  | Add a b iha ihb =>
    have ha : ScalarExprWF a := he.1
    have hb : ScalarExprWF b := he.2
    simp only [formLimbCap] at hcap ⊢
    rw [policy_state.state_form]
    apply WP.spec_bind (iha ha (by omega))
    intro left hl
    apply WP.spec_bind (ihb hb (by omega))
    intro right hr
    apply spec_mono (add_forms_spec state.val left right (expressionValue a) (expressionValue b)
      (formLimbCap a) (formLimbCap b) hl hr hlen (by omega))
    intro output hout
    refine formRep_congr state.val _ _ _ output hout ?_
    intro env
    simp [expressionValue, ScalarExprWF, ha, hb, absScalarExpr, SemArb.World.ScalarExpr.eval]
  | Neg a ih =>
    have ha : ScalarExprWF a := he
    simp only [formLimbCap] at hcap ⊢
    rw [policy_state.state_form]
    apply WP.spec_bind q_one_spec
    intro one ⟨ho, how, hos⟩
    apply WP.spec_bind (q_neg_spec one how)
    intro negative ⟨hn, hnw, hns⟩
    apply WP.spec_bind (ih ha (by omega))
    intro form hf
    apply spec_mono (scale_form_spec state.val negative form (expressionValue a)
      (formLimbCap a) 1 hnw (by omega) hf hlen (by omega))
    intro output hout
    refine formRep_congr state.val _ _ _ output hout ?_
    intro env
    simp [expressionValue, ScalarExprWF, ha, absScalarExpr, SemArb.World.ScalarExpr.eval, hn, ho]
  | Mul a b iha ihb =>
    have ha : ScalarExprWF a := he.1
    have hb : ScalarExprWF b := he.2
    rw [mul_command_eq, mul_cap_eq]
    rw [mul_cap_eq] at hcap
    cases hca : constantArg a with
    | some q =>
      have heqa := constantArg_some a q hca
      subst a
      simp only [constantArg] at hcap ⊢
      change 2 * (qLimbs q + formLimbCap b + 1) + 4 < Usize.max at hcap
      exact scaled_source_spec state q b true ha hb hlen (by omega) (ihb hb (by omega))
    | none =>
      simp only [hca] at hcap ⊢
      cases hcb : constantArg b with
      | some q =>
        have heqb := constantArg_some b q hcb
        subst b
        simp only [constantArg] at hcap ⊢
        change 2 * (qLimbs q + formLimbCap a + 1) + 4 < Usize.max at hcap
        exact scaled_source_spec state q a false hb ha hlen (by omega) (iha ha (by omega))
      | none =>
        simp only [hcb] at hcap ⊢
        exact opaque_form_spec state (.Mul a b) hlen he
  | DivOr a b o iha ihb iho | Least a b iha ihb | Greatest a b iha ihb
    | IfLe a b y n iha ihb ihy ihn | Round mode quantum a ih =>
    simpa only [policy_state.state_form, formLimbCap] using opaque_form_spec state _ hlen he

theorem state_form_sound (state : Slice Std.Usize) (expression : Expression)
    (form : policy_invariant.StateConstraint) (he : ScalarExprWF expression)
    (hlen : state.val.length < Usize.max)
    (hcap : 2 * (formLimbCap expression + 1) + 4 < Usize.max)
    (hresult : policy_state.state_form state expression = ok form) :
    ∀ env, constraintValue state.val form env = expressionValue expression env := by
  have h := state_form_spec state expression he hlen hcap
  rw [hresult, spec_ok] at h
  exact h.2.2

end SemArb.Realization.PolicyState
