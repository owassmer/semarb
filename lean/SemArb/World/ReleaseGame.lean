import SemArb.World.ContinuingPolicyDual

/-!
# One decision until release of native capital

A row is a persistent law, a column is a whole executable action. Each entry is a
conditional expected log wealth ratio and a conditional expected elapsed time,
not an expectation of their ratio. This game makes no assumption that a release
returns to a homothetic state. All admissible paths (including events of zero
probability) must separately satisfy the funding and wealth premises of the
moment calculation. The conclusion covers the supplied menu and laws only.
-/

set_option autoImplicit false
namespace SemArb.World.ReleaseGame

variable {A H : Type*} [Fintype A] [Fintype H]

structure Distribution {I : Type*} [Fintype I] (x : I → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ x i
  mass : ∑ i, x i = 1

private theorem positive {I : Type*} [Fintype I] {x : I → ℝ}
    (hx : Distribution x) {t : I → ℝ} (ht : ∀ i, 0 < t i) :
    0 < ∑ i, x i * t i := by
  have hex : ∃ i, 0 < x i := by
    by_contra! he
    have hz : ∑ i, x i ≤ 0 := Finset.sum_nonpos fun i _ => he i
    linarith [hx.mass]
  obtain ⟨i, hi⟩ := hex
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hx.nonneg j) (ht j).le)
    ⟨i, Finset.mem_univ i, mul_pos hi (ht i)⟩

/-- One action distribution, not the union of the actions in its support. -/
noncomputable def rate (x : A → ℝ) (gain time : H → A → ℝ) (h : H) : ℝ :=
  (∑ a, x a * gain h a) / (∑ a, x a * time h a)

/-- The LP rows are exactly excesses at the candidate lower and upper rates.
The upper dual need not be a law admitted by the market. For each competitor,
there exists an *original* law witnessing the bound, even when the laws assign
different probabilities to no fill and different times to recovery. -/
theorem bracket (gain lo hi time : H → A → ℝ) (L U : ℝ)
    (x : A → ℝ) (w : H → ℝ) (hx : Distribution x) (hw : Distribution w)
    (ht : ∀ h a, 0 < time h a)
    (henclose : ∀ h a, lo h a ≤ gain h a ∧ gain h a ≤ hi h a)
    (hl : ∀ h, 0 ≤ ∑ a, x a * (lo h a - L * time h a))
    (hu : ∀ a, ∑ h, w h * (hi h a - U * time h a) ≤ 0) :
    (∀ h, L ≤ rate x gain time h) ∧
    (∀ y : A → ℝ, Distribution y → ∃ h, rate y gain time h ≤ U) := by
  constructor
  · intro h
    apply (le_div_iff₀ (positive hx (ht h))).mpr
    have hle : 0 ≤ ∑ a, x a * (gain h a - L * time h a) :=
      (hl h).trans (Finset.sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (sub_le_sub_right (henclose h a).1 _) (hx.nonneg a))
    simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm (x _) L,
      ← Finset.mul_sum] at hle
    exact sub_nonneg.mp hle
  · intro y hy
    by_contra! bad
    have hpos : ∀ h, 0 < ∑ a, y a * (gain h a - U * time h a) := by
      intro h
      have hg := (lt_div_iff₀ (positive hy (ht h))).mp (bad h)
      simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm (y _) U,
        ← Finset.mul_sum]
      exact sub_pos.mpr hg
    have hp := positive hw hpos
    simp only [Finset.mul_sum] at hp
    rw [Finset.sum_comm] at hp
    refine (not_lt_of_ge (Finset.sum_nonpos ?_)) hp
    intro a _
    have hm := mul_nonpos_of_nonneg_of_nonpos (hy.nonneg a) (hu a)
    rw [Finset.mul_sum] at hm
    refine le_trans (Finset.sum_le_sum ?_) hm
    intro h _
    rw [mul_left_comm (w h) (y a)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (henclose h a).2 _) (hw.nonneg h)) (hy.nonneg a)

/-- The adverse completion of a fixed gain and a right-censored duration.
A statement about the infimum, not a claim the worst clock is attained. -/
theorem time_ray (g t L : ℝ) (ht : 0 < t) :
    (∀ d : ℝ, t ≤ d → L ≤ g / d) ↔ L ≤ min 0 (g / t) := by
  constructor
  · intro h
    refine le_min ?_ (h t le_rfl)
    by_contra! pos
    let d := max t ((g + 1) / L)
    have hd : t ≤ d := le_max_left _ _
    have h1 := (le_div_iff₀ (ht.trans_le hd)).mp (h d hd)
    have h2 := (div_le_iff₀ pos).mp (show (g + 1) / L ≤ d from le_max_right _ _)
    nlinarith
  · intro h d hd
    apply (le_div_iff₀ (ht.trans_le hd)).mpr
    obtain ⟨h0, hg⟩ := le_min_iff.mp h
    exact (mul_le_mul_of_nonpos_left hd h0).trans ((le_div_iff₀ ht).mp hg)

/-- Union of the two policy classes: the endpoint game on the bounded face,
or the full endpoint game clipped at zero. A feasible bounded policy is
also feasible in the second problem. No mass is conditioned away. -/
theorem recovery_feasible {P : Type*} (finite : P → Prop) (value : P → ℝ) (L : ℝ) :
    (∃ p, L ≤ value p ∧ (finite p ∨ L ≤ 0)) ↔
      (∃ p, finite p ∧ L ≤ value p) ∨ (L ≤ 0 ∧ ∃ p, L ≤ value p) := by
  constructor
  · rintro ⟨p, h, hf | hz⟩
    · exact Or.inl ⟨p, hf, h⟩
    · exact Or.inr ⟨hz, p, h⟩
  · rintro (⟨p, hf, h⟩ | ⟨hz, p, h⟩)
    · exact ⟨p, h, Or.inl hf⟩
    · exact ⟨p, h, Or.inr hz⟩

/-- At actual native balances a one-off increase is not a recurrent rate.
For example, a closed cycle at exactly the same wealth has zero total log gain. -/
theorem closed_native_cycle (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Real.log (b / a) + Real.log (a / b) = 0 := by
  rw [Real.log_div hb.ne' ha.ne', Real.log_div ha.ne' hb.ne']
  ring

end SemArb.World.ReleaseGame
