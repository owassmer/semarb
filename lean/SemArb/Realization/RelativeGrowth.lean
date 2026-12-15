import SemArb.Realization.Logarithm

/-! A common outcome prices both alternatives. The affine line under
`-log H` is computed from the upper endpoint of the extracted log evaluator.
The sign restriction on the regional term holds for any point in the
corresponding interval, including a singleton. -/

set_option autoImplicit false

namespace SemArb.Realization.RelativeGrowth

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.Logarithm

theorem hold_line (t upper m endpoint h : ℝ)
    (ht : 0 < t) (hh : 0 < h) (hu : Real.log t ≤ upper)
    (hm : m * (h - endpoint) ≤ 0) :
    1 - upper - m * endpoint + (m - 1 / t) * h ≤ -Real.log h := by
  have bound := Real.log_le_sub_one_of_pos (div_pos hh ht)
  rw [Real.log_div hh.ne' ht.ne'] at bound
  rw [show (1 : ℝ) / t = t⁻¹ from one_div t]
  rw [div_eq_mul_inv] at bound
  linarith

theorem same_law (Ω : Type) [Fintype Ω] (mass x h c lower : Ω → ℝ)
    (hp : ∀ w, 0 ≤ mass w) (hx : ∀ w, 0 < x w) (hh : ∀ w, 0 < h w)
    (hpoint : ∀ w, lower w ≤ (Real.log (x w) + c w) - (Real.log (h w) + c w)) :
    ∑ w, mass w * lower w ≤ ∑ w, mass w * Real.log (x w / h w) := by
  refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (hp w)
  rw [Real.log_div (hx w).ne' (hh w).ne']
  linarith [hpoint w]

theorem tangent_line_spec (t : num.PosQ) (m e : num.Q) (terms : Std.U64) (B : ℕ)
    (ht : PosQWF t) (hm : QWF m) (he : QWF e)
    (htb : posQLimbs t ≤ B) (hmb : qLimbs m ≤ B) (heb : qLimbs e ≤ B)
    (hlog : 1024 * logStorage B terms.val + 4096 < Usize.max)
    (hcap : 64 * (B + logStorage B terms.val + 8) < Usize.max) :
    factored.relative.tangent_line (.Of .Pos t) terms m e ⦃ result =>
      match result with
      | .None => False
      | .Some line => QWF line.1 ∧ QWF line.2 ∧
          ∀ h : ℝ, 0 < h → (absQ m : ℝ) * (h - (absQ e : ℝ)) ≤ 0 →
            (absQ line.1 : ℝ) + (absQ line.2 : ℝ) * h ≤ -Real.log h ⦄ := by
  unfold factored.relative.tangent_line factored.positive
  simp only [posQ_clone_eq, ok_bind]
  apply WP.spec_bind q_one_spec
  intro one ⟨ho, how, hol⟩
  apply WP.spec_bind (q_over_spec one .Pos t how ht (by omega))
  intro inv ⟨hi, hiw, hil⟩
  apply WP.spec_bind (log_interval_spec (.Of .Pos t) terms B ht htb hlog)
  intro result hresult
  cases result with
  | None =>
    have pos : 0 < absQ (.Of .Pos t) := by simpa [absQ, absSignQ] using absPosQ_pos t ht
    exact False.elim (not_le_of_gt pos hresult)
  | Some interval =>
    rcases hresult with ⟨_, hw, henc, _, hsize⟩
    apply WP.spec_bind (q_sub_spec one interval.upper how hw.2 (by omega))
    intro base ⟨hb, hbw, hbl⟩
    apply WP.spec_bind (q_mul_spec m e hm he (by omega))
    intro shift ⟨hs, hsw, hsl⟩
    apply WP.spec_bind (q_sub_spec base shift hbw hsw (by omega))
    intro intercept ⟨hc, hcw, _⟩
    apply WP.spec_bind (q_sub_spec m inv hm hiw (by omega))
    intro slope ⟨ha, haw, _⟩
    rw [spec_ok]
    refine ⟨hcw, haw, ?_⟩
    intro h hh hm'
    have hupper : Real.log (absPosQ t : ℝ) ≤ (absQ interval.upper : ℝ) := by
      simpa [absQ, absSignQ] using henc.2
    have ht' : 0 < (absPosQ t : ℝ) := by exact_mod_cast absPosQ_pos t ht
    simp only [hc, hb, hs, ha, hi, ho, absSignQ, one_mul]
    push_cast
    exact hold_line _ _ _ _ _ ht' hh hupper hm'

end SemArb.Realization.RelativeGrowth
