import SemArb.World.ReleaseGame

/-!
# Exact inversion under unknown dependence of execution and settlement

A vertex is a joint law of all settlement grades in a basket. One convex
mixture of those laws governs the whole intervention. An arbitrary part of
each grade may pay by the spendable deadline. The remainder receives only
the unresolved cash floor. No conditional independence is required.
-/

set_option autoImplicit false

namespace SemArb.World.Completion

open SemArb.World.ReleaseGame

variable {V G : Type*} [Fintype V] [Fintype G]

/-- The paid submeasure can depend on the entire settlement grade. -/
structure Coupling (p : V → G → ℝ) (w : V → ℝ) (x : G → ℝ) : Prop where
  weights : Distribution w
  nonneg : ∀ i, 0 ≤ x i
  paid : ∀ i, x i ≤ ∑ v, w v * p v i

/-- A cash comparison uses the same law in the resolved and unresolved
terms. The benchmark can include the competing log rate times elapsed time. -/
theorem excess (p : V → G → ℝ) (w : V → ℝ) (x credit : G → ℝ)
    (hw : Distribution w) (hp : ∀ v, Distribution (p v)) (low target : ℝ) :
    (∑ i, (x i * (Real.log (low + credit i) - target) +
      ((∑ v, w v * p v i) - x i) * (Real.log low - target))) =
    (∑ i, x i * (Real.log (low + credit i) - Real.log low)) - (target - Real.log low) := by
  have h : (∑ i, ∑ v, w v * p v i) = 1 := by
    rw [Finset.sum_comm]
    simpa only [← Finset.mul_sum, fun v => (hp v).mass, mul_one] using hw.mass
  calc
    _ = ∑ i, (x i * (Real.log (low + credit i) - Real.log low) -
        (∑ v, w v * p v i) * (target - Real.log low)) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
    _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h, one_mul]

private theorem cell (x m y g : ℝ) (hx : 0 ≤ x) (hm : x ≤ m) :
    x ≤ y * (x * g) + m * max (1 - y * g) 0 := by
  have h := mul_le_mul_of_nonneg_left (le_max_left (1 - y * g) 0) hx
  have k := mul_le_mul_of_nonneg_right hm (le_max_right (1 - y * g) 0)
  linarith

/-- An independently checkable slope at the adverse frontier certifies
all real mixtures and all executions, including interior optima. -/
theorem adverse_bound {p : V → G → ℝ} {w : V → ℝ} {x : G → ℝ}
    (h : Coupling p w x) (g : G → ℝ) (D y cut : ℝ) (hy : 0 ≤ y)
    (dual : ∀ v, (∑ i, p v i * max (1 - y * g i) 0) ≤ cut - y * D)
    (cost : (∑ i, x i * g i) ≤ D) : (∑ i, x i) ≤ cut := by
  have residual : (∑ i, (∑ v, w v * p v i) * max (1 - y * g i) 0) ≤ cut - y * D := by
    simp only [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ v, w v * (cut - y * D) := by
        apply Finset.sum_le_sum
        intro v _
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (dual v) (h.weights.nonneg v)
      _ = _ := by rw [← Finset.sum_mul, h.weights.mass, one_mul]
  have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    cell (x i) (∑ v, w v * p v i) y (g i) (h.nonneg i) (h.paid i))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at total
  linarith [mul_le_mul_of_nonneg_left cost hy]

/-- Matching primal and dual cash witnesses make the cutoff strict:
at equality the adverse execution still defeats the action. -/
theorem strict_iff (p : V → G → ℝ) (g : G → ℝ) (D y cut mass : ℝ)
    (hy : 0 ≤ y)
    (dual : ∀ v, (∑ i, p v i * max (1 - y * g i) 0) ≤ cut - y * D)
    (w : V → ℝ) (x : G → ℝ) (h : Coupling p w x)
    (paid : (∑ i, x i) = cut) (loss : (∑ i, x i * g i) ≤ D) :
    (∀ a b, Coupling p a b → mass ≤ ∑ i, b i → D < ∑ i, b i * g i) ↔ cut < mass := by
  constructor
  · intro beats
    by_contra! le
    exact (beats w x h (paid.symm ▸ le)).not_ge loss
  · intro above a b law floor
    by_contra! fail
    exact above.not_ge (floor.trans (adverse_bound law g D y cut hy dual fail))

/-- For outward log intervals the adverse primal uses the larger gain
and smaller deficit. The supporting slope uses the opposite endpoints. -/
theorem enclosed (p : V → G → ℝ) (lo gain hi : G → ℝ)
    (d D e y lower upper mass : ℝ)
    (hg : ∀ i, lo i ≤ gain i ∧ gain i ≤ hi i) (hd : d ≤ D ∧ D ≤ e)
    (hy : 0 ≤ y)
    (dual : ∀ v, (∑ i, p v i * max (1 - y * lo i) 0) ≤ upper - y * e)
    (w : V → ℝ) (x : G → ℝ) (h : Coupling p w x)
    (paid : (∑ i, x i) = lower) (loss : (∑ i, x i * hi i) ≤ d) :
    let beats := ∀ a b, Coupling p a b → mass ≤ ∑ i, b i → D < ∑ i, b i * gain i
    (beats → lower < mass) ∧ (upper < mass → beats) := by
  constructor
  · intro beats
    by_contra! le
    have adverse : (∑ i, x i * gain i) ≤ ∑ i, x i * hi i :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hg i).2 (h.nonneg i)
    exact (beats w x h (paid.symm ▸ le)).not_ge (adverse.trans (loss.trans hd.1))
  · intro above a b law floor
    by_contra! fail
    have adverse : (∑ i, b i * lo i) ≤ ∑ i, b i * gain i :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hg i).1 (law.nonneg i)
    exact above.not_ge (floor.trans (adverse_bound law lo e y upper hy dual
      (adverse.trans (fail.trans hd.2))))

end SemArb.World.Completion
