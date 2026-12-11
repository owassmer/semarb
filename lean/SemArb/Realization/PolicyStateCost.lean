import SemArb.Realization.PolicyState

/-! The state-linear normal form has a storage bound derived from its original expression.
Separating coefficients does not license a premise about the returned remainder's size. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace SemArb.Realization.PolicyStateCost

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.PolicyOperator
open SemArb.Realization.PolicyInvariant SemArb.Realization.PolicyState

theorem conjoin_spec {T : Type} (command : Result T) (P Q : T → Prop)
    (hp : command ⦃ P ⦄) (hq : command ⦃ Q ⦄) :
    command ⦃ result => P result ∧ Q result ⦄ := by
  obtain ⟨result, hrun, hp⟩ := exists_ok_of_spec hp
  rw [hrun, spec_ok] at hq ⊢
  exact ⟨hp, hq⟩

theorem opaque_form_remainder_spec (state : Slice Std.Usize) (expression : Expression)
    (hlen : state.val.length < Usize.max) :
    policy_state.opaque_form state expression ⦃ result => result.remainder = expression ⦄ := by
  unfold policy_state.opaque_form
  apply WP.spec_bind (opaque_loop_spec state hlen)
  intro coefficients _
  simp [expression_clone_eq]

theorem input_form_cost_spec (state : Slice Std.Usize) (coordinate : Std.Usize) (B : Nat)
    (hlen : state.val.length < Usize.max) :
    policy_state.input_form state coordinate ⦃ result =>
      expressionCost B result.remainder ≤ B + 1 ⦄ := by
  unfold policy_state.input_form
  apply WP.spec_bind (input_loop_spec state coordinate hlen)
  rintro ⟨coefficients, found⟩ _
  cases found <;> simp [num.Q.zero, constant_expression_eq, expressionCost, qLimbs]

theorem scale_form_remainder_spec (state : List Std.Usize) (coefficient : num.Q)
    (form : policy_invariant.StateConstraint) (value : (Std.Usize → ℚ) → ℚ)
    (A C : Nat) (hc : QWF coefficient) (hcs : qLimbs coefficient ≤ C)
    (hf : FormRep state value A form) (hlen : state.length < Usize.max)
    (hcap : 2 * (A + C) + 4 < Usize.max) :
    policy_state.scale_form coefficient form ⦃ result =>
      result.remainder = .Mul (.Const coefficient) form.remainder ⦄ := by
  unfold policy_state.scale_form
  apply WP.spec_bind (scale_loop_spec coefficient form state.length A C _ hc hcs
    (form_vector state value A form hf) hlen hcap)
  rintro ⟨remainder, coefficients⟩ ⟨rfl, _⟩
  simp [constant_expression_eq]

theorem add_forms_remainder_spec (state : List Std.Usize)
    (left right : policy_invariant.StateConstraint) (f g : (Std.Usize → ℚ) → ℚ)
    (A C : Nat) (hl : FormRep state f A left) (hr : FormRep state g C right)
    (hlen : state.length < Usize.max) (hcap : 2 * (A + C) + 4 < Usize.max) :
    policy_state.add_forms left right ⦃ result =>
      result.remainder = .Add left.remainder right.remainder ⦄ := by
  unfold policy_state.add_forms
  apply WP.spec_bind (add_loop_spec left right state.length A C _ _
    (form_vector state f A left hl) (form_vector state g C right hr) hlen hcap)
  rintro ⟨remainder, right1, coefficients⟩ ⟨rfl, rfl, _⟩
  simp [add_expression_eq]

/-- Only the syntax actually introduced by state-form normalization is charged here.
Unbounded coordinates remain unbounded; B concerns their machine representation. -/
def remainderCost (B : Nat) : Expression → Nat
  | .Const q => expressionCost B (.Const q)
  | .Input _ => B + 1
  | .Add a b => remainderCost B a + remainderCost B b + 1
  | .Neg a => remainderCost B a + 3
  | .Mul (.Const q) b => qLimbs q + remainderCost B b + 2
  | .Mul a (.Const q) => qLimbs q + remainderCost B a + 2
  | expression => expressionCost B expression

private def constantArg : Expression → Option num.Q
  | .Const q => some q
  | _ => none

private theorem constantArg_some (expression : Expression) (q : num.Q)
    (h : constantArg expression = some q) : expression = .Const q := by
  cases expression <;> simp_all [constantArg]

private theorem mul_caps (a b : Expression) (B : Nat) :
    formLimbCap (.Mul a b) = (match constantArg a with
      | some q => qLimbs q + formLimbCap b
      | none => match constantArg b with
        | some q => qLimbs q + formLimbCap a
        | none => 0) ∧
    remainderCost B (.Mul a b) = (match constantArg a with
      | some q => qLimbs q + remainderCost B b + 2
      | none => match constantArg b with
        | some q => qLimbs q + remainderCost B a + 2
        | none => expressionCost B (.Mul a b)) := by
  cases a <;> cases b <;> exact ⟨rfl, rfl⟩

private theorem mul_command_eq (state : Slice Std.Usize) (a b : Expression) :
    policy_state.state_form state (.Mul a b) = (match constantArg a with
      | some q => do let form ← policy_state.state_form state b
                     policy_state.scale_form q form
      | none => match constantArg b with
        | some q => do let form ← policy_state.state_form state a
                       policy_state.scale_form q form
        | none => policy_state.opaque_form state (.Mul a b)) := by
  cases a <;> cases b <;> simp only [policy_state.state_form, constantArg]

/-- Actual state-form construction, with its remainder bounded by the original grammar.
This strengthens the semantic refinement without assuming anything about a computed output. -/
theorem state_form_cost_spec (state : Slice Std.Usize) (expression : Expression) (B : Nat)
    (he : ScalarExprWF expression) (hlen : state.val.length < Usize.max)
    (hcap : 2 * (formLimbCap expression + 1) + 4 < Usize.max) :
    policy_state.state_form state expression ⦃ form =>
      expressionCost B form.remainder ≤ remainderCost B expression ⦄ := by
  induction expression with
  | Const q =>
    rw [policy_state.state_form]
    refine spec_mono (opaque_form_remainder_spec state (.Const q) hlen) ?_
    intro result hresult
    simp [hresult, remainderCost]
  | Input coordinate =>
    simpa only [policy_state.state_form, remainderCost] using
      input_form_cost_spec state coordinate B hlen
  | Add a b iha ihb =>
    rw [policy_state.state_form]
    have hacap : 2 * (formLimbCap a + 1) + 4 < Usize.max := by
      simp only [formLimbCap] at hcap
      omega
    have hbcap : 2 * (formLimbCap b + 1) + 4 < Usize.max := by
      simp only [formLimbCap] at hcap
      omega
    apply WP.spec_bind (conjoin_spec _ _ _ (state_form_spec state a he.1 hlen hacap) (iha he.1 hacap))
    rintro left ⟨hl, hlcost⟩
    apply WP.spec_bind (conjoin_spec _ _ _ (state_form_spec state b he.2 hlen hbcap) (ihb he.2 hbcap))
    rintro right ⟨hr, hrcost⟩
    refine spec_mono (add_forms_remainder_spec state.val left right _ _ _ _ hl hr hlen
      (by simp only [formLimbCap] at hcap; omega)) ?_
    intro result hresult
    simp only [hresult, expressionCost, remainderCost]
    omega
  | Neg a ih =>
    rw [policy_state.state_form]
    apply WP.spec_bind q_one_spec
    rintro one ⟨_, how, hol⟩
    apply WP.spec_bind (q_neg_spec one how)
    rintro negative ⟨_, hnw, hnl⟩
    have hacap : 2 * (formLimbCap a + 1) + 4 < Usize.max := by
      simp only [formLimbCap] at hcap
      omega
    apply WP.spec_bind (conjoin_spec _ _ _ (state_form_spec state a he hlen hacap) (ih he hacap))
    rintro form ⟨hf, hfcost⟩
    refine spec_mono (scale_form_remainder_spec state.val negative form _ (formLimbCap a) 1
      hnw (by omega) hf hlen (by omega)) ?_
    intro result hresult
    simp only [hresult, expressionCost, remainderCost]
    omega
  | Mul a b iha ihb =>
    rw [mul_command_eq]
    rw [(mul_caps a b B).1] at hcap
    rw [(mul_caps a b B).2]
    cases hca : constantArg a with
    | some coefficient =>
      have hac := constantArg_some a coefficient hca
      subst a
      simp only [constantArg] at hcap ⊢
      change 2 * (qLimbs coefficient + formLimbCap b + 1) + 4 < Usize.max at hcap
      have hacap : 2 * (formLimbCap b + 1) + 4 < Usize.max := by omega
      apply WP.spec_bind (conjoin_spec _ _ _ (state_form_spec state b he.2 hlen hacap) (ihb he.2 hacap))
      rintro form ⟨hf, hfcost⟩
      refine spec_mono (scale_form_remainder_spec state.val coefficient form _ (formLimbCap b)
        (qLimbs coefficient) he.1 le_rfl hf hlen (by omega)) ?_
      intro result hresult
      simp only [hresult, expressionCost]
      omega
    | none =>
      simp only [hca] at hcap ⊢
      cases hcb : constantArg b with
      | some coefficient =>
        have hbc := constantArg_some b coefficient hcb
        subst b
        simp only [constantArg] at hcap ⊢
        change 2 * (qLimbs coefficient + formLimbCap a + 1) + 4 < Usize.max at hcap
        have hacap : 2 * (formLimbCap a + 1) + 4 < Usize.max := by omega
        apply WP.spec_bind (conjoin_spec _ _ _ (state_form_spec state a he.1 hlen hacap) (iha he.1 hacap))
        rintro form ⟨hf, hfcost⟩
        refine spec_mono (scale_form_remainder_spec state.val coefficient form _ (formLimbCap a)
          (qLimbs coefficient) he.2 le_rfl hf hlen (by omega)) ?_
        intro result hresult
        simp only [hresult, expressionCost]
        omega
      | none =>
        refine spec_mono (opaque_form_remainder_spec state (.Mul a b) hlen) ?_
        intro result hresult
        simp [hresult]
  | DivOr a b otherwise iha ihb iho | Least a b iha ihb | Greatest a b iha ihb
    | IfLe a b yes no iha ihb ihy ihn | Round mode quantum a ih =>
    rw [policy_state.state_form]
    refine spec_mono (opaque_form_remainder_spec state _ hlen) ?_
    intro result hresult
    simp [hresult, remainderCost]

theorem state_form_storage_spec (state : Slice Std.Usize) (expression : Expression) (B : Nat)
    (he : ScalarExprWF expression) (hlen : state.val.length < Usize.max)
    (hcap : 2 * (formLimbCap expression + 1) + 4 < Usize.max) :
    policy_state.state_form state expression ⦃ form =>
      FormRep state.val (expressionValue expression) (formLimbCap expression) form ∧
      expressionCost B form.remainder ≤ remainderCost B expression ⦄ :=
  conjoin_spec _ _ _ (state_form_spec state expression he hlen hcap)
    (state_form_cost_spec state expression B he hlen hcap)

end SemArb.Realization.PolicyStateCost
