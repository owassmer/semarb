import SemArb.Realization.Conservation

/-! Source cash expressions retain their continuous coordinates. Endpoint reduction is licensed
by a structural affine certificate, never by matching a few sampled evaluations. -/

set_option autoImplicit false

namespace SemArb.Realization.PolicyExpression

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers

private theorem bool_and_spec (left right : Result Bool) (P Q : Prop)
    (hl : left ⦃ b => b = true ↔ P ⦄) (hr : right ⦃ b => b = true ↔ Q ⦄) :
    (do let b ← left; if b then right else ok false) ⦃ b => b = true ↔ P ∧ Q ⦄ := by
  apply WP.spec_bind hl
  intro b hb
  cases b with
  | false =>
    simp only [Bool.false_eq_true, false_iff] at hb
    simp [hb]
  | true =>
    have hp : P := hb.mp rfl
    simpa [hp] using hr

def CoordinateFree (coordinate : Std.Usize) : amount.ScalarExpr Std.Usize → Prop
  | .Const _ => True
  | .Input i => i ≠ coordinate
  | .Add a b | .Mul a b | .Least a b | .Greatest a b =>
      CoordinateFree coordinate a ∧ CoordinateFree coordinate b
  | .Neg a | .Round _ _ a => CoordinateFree coordinate a
  | .DivOr a b o => CoordinateFree coordinate a ∧ CoordinateFree coordinate b ∧ CoordinateFree coordinate o
  | .IfLe a b y n => CoordinateFree coordinate a ∧ CoordinateFree coordinate b ∧
      CoordinateFree coordinate y ∧ CoordinateFree coordinate n

def CoordinateAffine (coordinate : Std.Usize) : amount.ScalarExpr Std.Usize → Prop
  | .Const _ | .Input _ => True
  | .Add a b => CoordinateAffine coordinate a ∧ CoordinateAffine coordinate b
  | .Mul a b => (CoordinateFree coordinate a ∧ CoordinateAffine coordinate b) ∨
      (CoordinateAffine coordinate a ∧ CoordinateFree coordinate b)
  | .Neg a => CoordinateAffine coordinate a
  | .DivOr a b o => CoordinateFree coordinate b ∧ CoordinateAffine coordinate a ∧ CoordinateAffine coordinate o
  | .Least a b | .Greatest a b => CoordinateFree coordinate a ∧ CoordinateFree coordinate b
  | .IfLe a b y n => CoordinateFree coordinate a ∧ CoordinateFree coordinate b ∧
      CoordinateAffine coordinate y ∧ CoordinateAffine coordinate n
  | .Round _ _ a => CoordinateFree coordinate a

theorem expression_is_constant_spec (expression : amount.ScalarExpr Std.Usize) (coordinate : Std.Usize) :
    policy_expression.expression_is_constant expression coordinate ⦃ result =>
      result = true ↔ CoordinateFree coordinate expression ⦄ := by
  induction expression with
  | Const q => simp [policy_expression.expression_is_constant, CoordinateFree]
  | Input i => simp [policy_expression.expression_is_constant, CoordinateFree]
  | Neg a ih => simpa [policy_expression.expression_is_constant, CoordinateFree] using ih
  | Round mode quantum a ih => simpa [policy_expression.expression_is_constant, CoordinateFree] using ih
  | Add a b iha ihb | Mul a b iha ihb | Least a b iha ihb | Greatest a b iha ihb =>
    rw [policy_expression.expression_is_constant]
    exact bool_and_spec _ _ _ _ iha ihb
  | DivOr a b o iha ihb iho =>
    rw [policy_expression.expression_is_constant]
    exact bool_and_spec _ _ _ _ iha (bool_and_spec _ _ _ _ ihb iho)
  | IfLe a b y n iha ihb ihy ihn =>
    rw [policy_expression.expression_is_constant]
    exact bool_and_spec _ _ _ _ iha (bool_and_spec _ _ _ _ ihb (bool_and_spec _ _ _ _ ihy ihn))

theorem expression_is_affine_spec (expression : amount.ScalarExpr Std.Usize) (coordinate : Std.Usize) :
    policy_expression.expression_is_affine expression coordinate ⦃ result =>
      result = true ↔ CoordinateAffine coordinate expression ⦄ := by
  induction expression with
  | Const q => simp [policy_expression.expression_is_affine, CoordinateAffine]
  | Input i => simp [policy_expression.expression_is_affine, CoordinateAffine]
  | Neg a ih => simpa [policy_expression.expression_is_affine, CoordinateAffine] using ih
  | Add a b iha ihb =>
    rw [policy_expression.expression_is_affine]
    exact bool_and_spec _ _ _ _ iha ihb
  | Mul a b iha ihb =>
    rw [policy_expression.expression_is_affine]
    apply WP.spec_bind (expression_is_constant_spec a coordinate)
    intro freeA hfreeA
    cases freeA with
    | false =>
      have hn : ¬ CoordinateFree coordinate a := by simpa using hfreeA
      simpa [CoordinateAffine, hn] using
        bool_and_spec _ _ _ _ iha (expression_is_constant_spec b coordinate)
    | true =>
      have hf : CoordinateFree coordinate a := hfreeA.mp rfl
      apply WP.spec_bind ihb
      intro affineB haffineB
      cases affineB with
      | true => simp [CoordinateAffine, hf, haffineB.mp rfl]
      | false =>
        have hn : ¬ CoordinateAffine coordinate b := by simpa using haffineB
        simpa [CoordinateAffine, hn] using
          bool_and_spec _ _ _ _ iha (expression_is_constant_spec b coordinate)
  | DivOr a b o iha ihb iho =>
    rw [policy_expression.expression_is_affine]
    exact bool_and_spec _ _ _ _ (expression_is_constant_spec b coordinate)
      (bool_and_spec _ _ _ _ iha iho)
  | Least a b iha ihb | Greatest a b iha ihb =>
    rw [policy_expression.expression_is_affine]
    exact bool_and_spec _ _ _ _ (expression_is_constant_spec a coordinate)
      (expression_is_constant_spec b coordinate)
  | IfLe a b y n iha ihb ihy ihn =>
    rw [policy_expression.expression_is_affine]
    exact bool_and_spec _ _ _ _ (expression_is_constant_spec a coordinate)
      (bool_and_spec _ _ _ _ (expression_is_constant_spec b coordinate)
        (bool_and_spec _ _ _ _ ihy ihn))
  | Round mode quantum a ih =>
    simpa [policy_expression.expression_is_affine, CoordinateAffine] using
      expression_is_constant_spec a coordinate

def coordinateEnv (env : Std.Usize → ℚ) (coordinate : Std.Usize) (value : ℚ) : Std.Usize → ℚ :=
  fun i => if i = coordinate then value else env i

theorem coordinate_free_eval (expression : amount.ScalarExpr Std.Usize) (coordinate : Std.Usize)
    (hwf : ScalarExprWF expression) (hfree : CoordinateFree coordinate expression)
    (env : Std.Usize → ℚ) (value : ℚ) :
    (absScalarExpr id expression hwf).eval (coordinateEnv env coordinate value) =
      (absScalarExpr id expression hwf).eval env := by
  induction expression with
  | Const q => rfl
  | Input i =>
    have hi : i ≠ coordinate := hfree
    simp [absScalarExpr, SemArb.World.ScalarExpr.eval, coordinateEnv, hi]
  | Add a b iha ihb | Mul a b iha ihb | Least a b iha ihb | Greatest a b iha ihb =>
    simp only [absScalarExpr, SemArb.World.ScalarExpr.eval]
    rw [iha hwf.1 hfree.1, ihb hwf.2 hfree.2]
  | Neg a ih =>
    simp only [absScalarExpr, SemArb.World.ScalarExpr.eval]
    rw [ih hwf hfree]
  | DivOr a b o iha ihb iho =>
    simp only [absScalarExpr, SemArb.World.ScalarExpr.eval]
    rw [iha hwf.1 hfree.1, ihb hwf.2.1 hfree.2.1, iho hwf.2.2 hfree.2.2]
  | IfLe a b y n iha ihb ihy ihn =>
    simp only [absScalarExpr, SemArb.World.ScalarExpr.eval]
    rw [iha hwf.1 hfree.1, ihb hwf.2.1 hfree.2.1,
      ihy hwf.2.2.1 hfree.2.2.1, ihn hwf.2.2.2 hfree.2.2.2]
  | Round mode quantum a ih =>
    simp only [absScalarExpr, SemArb.World.ScalarExpr.eval]
    rw [ih hwf.2 hfree]

/-- The syntactic certificate gives one affine function on the entire rational coordinate,
with the same other source inputs throughout. -/
theorem coordinate_affine_eval (expression : amount.ScalarExpr Std.Usize) (coordinate : Std.Usize)
    (hwf : ScalarExprWF expression) (haffine : CoordinateAffine coordinate expression)
    (env : Std.Usize → ℚ) :
    ∃ constant slope : ℚ, ∀ value : ℚ,
      (absScalarExpr id expression hwf).eval (coordinateEnv env coordinate value) =
        constant + slope * value := by
  induction expression with
  | Const q => exact ⟨absQ q, 0, by intro x; simp [absScalarExpr, SemArb.World.ScalarExpr.eval]⟩
  | Input i =>
    by_cases hi : i = coordinate
    · exact ⟨0, 1, by intro x; simp [absScalarExpr, SemArb.World.ScalarExpr.eval, coordinateEnv, hi]⟩
    · exact ⟨env i, 0, by intro x; simp [absScalarExpr, SemArb.World.ScalarExpr.eval, coordinateEnv, hi]⟩
  | Add a b iha ihb =>
    obtain ⟨ca, sa, ha⟩ := iha hwf.1 haffine.1
    obtain ⟨cb, sb, hb⟩ := ihb hwf.2 haffine.2
    refine ⟨ca + cb, sa + sb, ?_⟩
    intro x
    simp only [absScalarExpr, SemArb.World.ScalarExpr.eval, ha x, hb x]
    ring
  | Mul a b iha ihb =>
    rcases haffine with hab | hab
    · obtain ⟨cb, sb, hb⟩ := ihb hwf.2 hab.2
      let ca := (absScalarExpr id a hwf.1).eval env
      refine ⟨ca * cb, ca * sb, ?_⟩
      intro x
      simp only [absScalarExpr, SemArb.World.ScalarExpr.eval]
      rw [coordinate_free_eval a coordinate hwf.1 hab.1 env x, hb x]
      dsimp [ca]
      ring
    · obtain ⟨ca, sa, ha⟩ := iha hwf.1 hab.1
      let cb := (absScalarExpr id b hwf.2).eval env
      refine ⟨ca * cb, sa * cb, ?_⟩
      intro x
      simp only [absScalarExpr, SemArb.World.ScalarExpr.eval]
      rw [ha x, coordinate_free_eval b coordinate hwf.2 hab.2 env x]
      dsimp [cb]
      ring
  | Neg a ih =>
    obtain ⟨c, s, h⟩ := ih hwf haffine
    refine ⟨-c, -s, ?_⟩
    intro x
    simp only [absScalarExpr, SemArb.World.ScalarExpr.eval, h x]
    ring
  | DivOr a b o iha ihb iho =>
    let denominator := (absScalarExpr id b hwf.2.1).eval env
    by_cases hz : denominator = 0
    · obtain ⟨c, s, h⟩ := iho hwf.2.2 haffine.2.2
      refine ⟨c, s, ?_⟩
      intro x
      simp only [absScalarExpr, SemArb.World.ScalarExpr.eval]
      rw [coordinate_free_eval b coordinate hwf.2.1 haffine.1 env x]
      simpa [denominator, hz] using h x
    · obtain ⟨c, s, h⟩ := iha hwf.1 haffine.2.1
      refine ⟨c / denominator, s / denominator, ?_⟩
      intro x
      simp only [absScalarExpr, SemArb.World.ScalarExpr.eval]
      rw [coordinate_free_eval b coordinate hwf.2.1 haffine.1 env x]
      change (if denominator = 0 then _ else _) = _
      rw [ite_eq_right hz, h x]
      ring
  | Least a b iha ihb | Greatest a b iha ihb =>
    refine ⟨(absScalarExpr id _ hwf).eval env, 0, ?_⟩
    intro x
    simpa using coordinate_free_eval _ coordinate hwf haffine env x
  | IfLe a b y n iha ihb ihy ihn =>
    by_cases hcondition : (absScalarExpr id a hwf.1).eval env ≤ (absScalarExpr id b hwf.2.1).eval env
    · obtain ⟨c, s, h⟩ := ihy hwf.2.2.1 haffine.2.2.1
      refine ⟨c, s, ?_⟩
      intro x
      simp only [absScalarExpr, SemArb.World.ScalarExpr.eval]
      rw [coordinate_free_eval a coordinate hwf.1 haffine.1 env x,
        coordinate_free_eval b coordinate hwf.2.1 haffine.2.1 env x, ite_eq_left hcondition]
      exact h x
    · obtain ⟨c, s, h⟩ := ihn hwf.2.2.2 haffine.2.2.2
      refine ⟨c, s, ?_⟩
      intro x
      simp only [absScalarExpr, SemArb.World.ScalarExpr.eval]
      rw [coordinate_free_eval a coordinate hwf.1 haffine.1 env x,
        coordinate_free_eval b coordinate hwf.2.1 haffine.2.1 env x, ite_eq_right hcondition]
      exact h x
  | Round mode quantum a ih =>
    refine ⟨(absScalarExpr id _ hwf).eval env, 0, ?_⟩
    intro x
    simpa using coordinate_free_eval _ coordinate hwf haffine env x

/-- Every rational value in the original continuous interval lies between the two endpoint
cash values. The interval has not been replaced by two possible worlds. -/
theorem affine_interval_bounds (expression : amount.ScalarExpr Std.Usize) (coordinate : Std.Usize)
    (hwf : ScalarExprWF expression) (haffine : CoordinateAffine coordinate expression)
    (env : Std.Usize → ℚ) (lower value upper : ℚ)
    (hl : lower ≤ value) (hu : value ≤ upper) :
    let f := fun x => (absScalarExpr id expression hwf).eval (coordinateEnv env coordinate x)
    min (f lower) (f upper) ≤ f value ∧ f value ≤ max (f lower) (f upper) := by
  obtain ⟨c, s, h⟩ := coordinate_affine_eval expression coordinate hwf haffine env
  dsimp only
  rw [h lower, h value, h upper]
  by_cases hs : 0 ≤ s
  · have hlo : c + s * lower ≤ c + s * value := by
      linarith [mul_le_mul_of_nonneg_left hl hs]
    have hup : c + s * value ≤ c + s * upper := by
      linarith [mul_le_mul_of_nonneg_left hu hs]
    exact ⟨le_trans (min_le_left _ _) hlo, le_trans hup (le_max_right _ _)⟩
  · have hs' : s ≤ 0 := le_of_not_ge hs
    have hlo : c + s * upper ≤ c + s * value := by
      linarith [mul_le_mul_of_nonpos_left hu hs']
    have hup : c + s * value ≤ c + s * lower := by
      linarith [mul_le_mul_of_nonpos_left hl hs']
    exact ⟨le_trans (min_le_right _ _) hlo, le_trans hup (le_max_left _ _)⟩

end SemArb.Realization.PolicyExpression
