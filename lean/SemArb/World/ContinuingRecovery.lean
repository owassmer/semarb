import SemArb.World.PolicyCertificate

/-!
# Initial-state occupation and unbounded recovery clocks

A fixed admissible information policy and one persistent law give a stochastic
matrix. Its classes need not communicate and may be periodic. A stationary row
alone permits picking an arbitrary favorable closed class. A second signed row
links the occupation to the *given* initial state. Both rows are witnesses of
proposer::growth::continuing_recovery, not assumptions of ergodicity.

The objective is cumulative expected log gain divided by cumulative expected
duration. Each completion fixes finite conditional means. Changing a clock may
not change P or gain in this theorem: if funding or carry changes, the model
must retain that additional path instead.
-/

set_option autoImplicit false
namespace SemArb.World.ContinuingRecovery
open Filter Topology PolicyCertificate
open scoped BigOperators

variable {S : Type*} [Fintype S]

def dot (a b : S → ℝ) : ℝ := ∑ i, a i * b i

def advance (P : S → S → ℝ) (f : S → ℝ) (i : S) : ℝ := dot (P i) f

open Classical in
structure Occupation (P : S → S → ℝ) (start : S) (u v : S → ℝ) : Prop where
  nonnegative : ∀ i j, 0 ≤ P i j
  stochastic : ∀ i, ∑ j, P i j = 1
  stationary : ∀ j, ∑ i, u i * P i j = u j
  initial : ∀ j, u j + v j - ∑ i, v i * P i j = if j = start then 1 else 0
  weights : ∀ j, 0 ≤ u j
  mass : ∑ j, u j = 1

variable {P : S → S → ℝ} {start : S} {u v : S → ℝ}

private theorem move (a f : S → ℝ) :
    dot a (advance P f) = ∑ j, (∑ i, a i * P i j) * f j := by
  simp only [advance, dot, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

private theorem drift (h : Occupation P start u v) (f : S → ℝ) :
    f start + dot v (advance P f) - dot v f = dot u f := by
  classical
  have H : dot u f + dot v f - dot v (advance P f) = f start := by
    rw [move]; unfold dot
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    simp_rw [← add_mul, ← sub_mul, h.initial]
    simp
  linarith

/-- Exact endpoint bias formula: no Cesàro mixing-speed assumption. -/
theorem cumulative (h : Occupation P start u v) (f : S → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, ((advance P)^[k] f) start) =
      n * dot u f + dot v f - dot v ((advance P)^[n] f) := by
  let g := fun k => ((advance P)^[k] f) start
  let b := fun k => dot v ((advance P)^[k] f)
  have invariant (k : ℕ) : dot u ((advance P)^[k] f) = dot u f := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',move]; simp_rw [h.stationary]; exact ih
  have step (k : ℕ) : g k + b (k+1) - b k = dot u f := by
    dsimp only [g,b]; rw [Function.iterate_succ_apply',drift h,invariant]
  have hi := finite_horizon_upper g (fun _ => 1) b (dot u f) n
    (fun k _ => by rw [step,mul_one])
  have lo := finite_horizon_lower g (fun _ => 1) b (dot u f) n
    (fun k _ => by rw [step,mul_one])
  simpa [g,b,mul_comm] using le_antisymm hi lo

private theorem bound (h : Occupation P start u v) (f : S → ℝ) (n : ℕ) (i : S) :
    |((advance P)^[n] f) i| ≤ ∑ j, |f j| := by
  induction n generalizing i with
  | zero => exact Finset.single_le_sum (f:=fun j => |f j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  | succ n ih =>
    rw [Function.iterate_succ_apply']; unfold advance dot
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ j, P i j * ∑ k, |f k| := Finset.sum_le_sum fun j _ => by
        rw [abs_mul, abs_of_nonneg (h.nonnegative i j)]
        exact mul_le_mul_of_nonneg_left (ih j) (h.nonnegative i j)
      _ = _ := by rw [← Finset.sum_mul,h.stochastic,one_mul]

theorem average (h : Occupation P start u v) (f : S → ℝ) :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, ((advance P)^[k] f) start) / (n:ℝ))
      atTop (𝓝 (dot u f)) := by
  let B := (∑ j, |v j|) * ∑ j, |f j|
  have b (n : ℕ) : |dot v ((advance P)^[n] f)| ≤ B := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    unfold B; rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (bound h f n j) (abs_nonneg _)
  have z : Tendsto (fun _ : ℕ => dot u f) atTop (𝓝 (dot u f)) := tendsto_const_nhds
  have d (a : ℝ) : Tendsto (fun n : ℕ => a / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using z.add (d (dot v f - B)))
    (by simpa using z.add (d (dot v f + B))) ?_ ?_
  all_goals
    filter_upwards [eventually_gt_atTop 0] with n hn
    have np : (0:ℝ) < n := by exact_mod_cast hn
    rw [cumulative h]
    field_simp
    linarith [(abs_le.mp (b n)).1,(abs_le.mp (b n)).2]

/-- The occupied gain and clock must be summed separately across classes. -/
theorem rate (h : Occupation P start u v) (g t : S → ℝ) (ht : 0 < dot u t) :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, ((advance P)^[k] g) start) /
      (∑ k ∈ Finset.range n, ((advance P)^[k] t) start)) atTop (𝓝 (dot u g / dot u t)) := by
  apply ((average h g).div (average h t) ht.ne').congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact div_div_div_cancel_right₀ (by exact_mod_cast hn.ne' : (n:ℝ) ≠ 0) _ _

/-- If a marked path has positive stationary mass, every finite duration
above D is available under the independent clock-extension premise. -/
theorem clock_inf (g D : ℝ) (hp : 0 < D) :
    IsGLB {r | ∃ d : ℝ, D ≤ d ∧ r = g/d} (min (g/D) 0) := by
  constructor
  · rintro _ ⟨d,hd,rfl⟩
    rcases le_total 0 g with pos|neg
    · exact (min_le_right _ _).trans (div_nonneg pos (hp.le.trans hd))
    · apply (min_le_left _ _).trans
      rw [div_le_div_iff₀ hp (hp.trans_le hd)]
      exact mul_le_mul_of_nonpos_left hd neg
  · intro r hr
    apply le_min (hr ⟨D,le_rfl,rfl⟩)
    by_contra! h
    let d := max D (g/r+1)
    have hd : D ≤ d := le_max_left _ _
    have hi := hr (show g/d ∈ {x | ∃ d : ℝ, D ≤ d ∧ x = g/d} from ⟨d,hd,rfl⟩)
    have hlo : g/r < d := by dsimp [d]; exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
    rw [div_lt_iff₀ h] at hlo
    rw [le_div_iff₀ (hp.trans_le hd)] at hi
    linarith

/-- Delay on an unoccupied edge cannot change the limiting rate. On an
occupied edge of weight w = u(s) π(a|s) P(o|a), all larger finite mean clocks
are reachable by extending just that one outcome. -/
theorem marked_clock (g D w : ℝ) (hd : 0 < D) (hw : 0 ≤ w) :
    IsGLB {r | ∃ t : ℝ, 0 ≤ t ∧ r = g/(D+w*t)}
      (if w = 0 then g/D else min (g/D) 0) := by
  by_cases wz : w = 0
  · subst w
    have he : {r | ∃ t : ℝ, 0 ≤ t ∧ r = g/(D+0*t)} = {g/D} := by
      ext r; simp; intro _; exact ⟨0,le_rfl⟩
    rw [he,ite_eq_left rfl]; exact isGLB_singleton
  · have wp := lt_of_le_of_ne hw (Ne.symm wz)
    have he : {r | ∃ t : ℝ, 0 ≤ t ∧ r = g/(D+w*t)} = {r | ∃ d : ℝ, D ≤ d ∧ r = g/d} := by
      ext r; constructor
      · rintro ⟨t,ht,rfl⟩
        exact ⟨_,le_add_of_nonneg_right (mul_nonneg hw ht),rfl⟩
      · rintro ⟨d,h,rfl⟩
        refine ⟨(d-D)/w,div_nonneg (by linarith) hw,?_⟩
        rw [mul_div_cancel₀ _ wp.ne',add_sub_cancel]
    rw [he,ite_eq_right wz]; exact clock_inf g D hd

/-- A finite upper on a negative realized rate is different from an upper
on its worst completion. These bounds enclose every admissible clock. -/
theorem all_completions {g L U d D : ℝ} (hg : L ≤ g) (hu : g ≤ U)
    (hD : 0 < D) (hd : D ≤ d) :
    min (L/D) 0 ≤ g/d ∧ g/d ≤ max (U/D) 0 := by
  have hp := hD.trans_le hd
  have hlo := (clock_inf L D hD).1 (show L/d ∈ {r | ∃ t : ℝ, D ≤ t ∧ r = L/t} from ⟨d,hd,rfl⟩)
  have hhi := (clock_inf (-U) D hD).1 (show -U/d ∈ {r | ∃ t : ℝ, D ≤ t ∧ r = -U/t} from ⟨d,hd,rfl⟩)
  refine ⟨hlo.trans (div_le_div_of_nonneg_right hg hp.le), (div_le_div_of_nonneg_right hu hp.le).trans ?_⟩
  have := neg_le_neg hhi
  rw [neg_div,neg_div,neg_neg] at this
  exact this.trans (by rcases le_total (-(U/D)) 0 with hn|hn
                       · rw [min_eq_left hn,neg_neg]; exact le_max_left _ _
                       · rw [min_eq_right hn,neg_zero]; exact le_max_right _ _)

end SemArb.World.ContinuingRecovery
