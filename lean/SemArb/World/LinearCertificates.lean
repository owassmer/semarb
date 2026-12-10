module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp

/-!
# Exact linear-programming certificates

Mathematical contract for `exact::certificate::check_lp_solution`: standard-form minimization,
primal/dual bounds, Farkas infeasibility, and an improving feasible ray. All data and all
certificates are rational. No solver status, optimal-solver assumption, or strong-duality
assumption enters these soundness proofs. Finite index types encode the dimensions that the
runtime checks before arithmetic.

The column-extension results explain exactly when a retained certificate survives discovery of
another trade. The lattice result closes an integer optimization gap without treating an LP
relaxation as an integer optimizer. These are mathematical specifications, not proofs about the
extracted Rust control flow.
-/

set_option autoImplicit false

public section

namespace SemArb.World.LinearCertificates

open scoped BigOperators

variable {I J : Type*} [Fintype I] [Fintype J]

def dot (a b : J → ℚ) : ℚ := ∑ j, a j * b j

def rowValue (A : I → J → ℚ) (x : J → ℚ) (i : I) : ℚ :=
  ∑ j, A i j * x j

def columnValue (A : I → J → ℚ) (y : I → ℚ) (j : J) : ℚ :=
  ∑ i, A i j * y i

def PrimalFeasible (A : I → J → ℚ) (b : I → ℚ) (x : J → ℚ) : Prop :=
  (∀ j, 0 ≤ x j) ∧ ∀ i, rowValue A x i = b i

def DualFeasible (A : I → J → ℚ) (c : J → ℚ) (y : I → ℚ) : Prop :=
  ∀ j, columnValue A y j ≤ c j

theorem transpose_identity (A : I → J → ℚ) (x : J → ℚ) (y : I → ℚ) :
    dot y (rowValue A x) = dot (columnValue A y) x := by
  unfold dot rowValue columnValue
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- A checked dual is a lower bound on *every* feasible primal, not just the submitted point. -/
theorem weak_duality (A : I → J → ℚ) (b y : I → ℚ) (c x : J → ℚ)
    (hx : PrimalFeasible A b x) (hy : DualFeasible A c y) :
    dot y b ≤ dot c x := by
  have heq : rowValue A x = b := funext hx.2
  rw [← heq, transpose_identity]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hy j) (hx.1 j)

theorem zero_gap_optimal (A : I → J → ℚ) (b y : I → ℚ) (c x : J → ℚ)
    (hx : PrimalFeasible A b x) (hy : DualFeasible A c y)
    (hgap : dot c x = dot y b) :
    PrimalFeasible A b x ∧ ∀ z, PrimalFeasible A b z → dot c x ≤ dot c z := by
  refine ⟨hx, ?_⟩
  intro z hz
  rw [hgap]
  exact weak_duality A b y c z hz hy

theorem objective_gap_bound (A : I → J → ℚ) (b y : I → ℚ) (c x : J → ℚ)
    (hy : DualFeasible A c y) (ε : ℚ) (hgap : dot c x - dot y b ≤ ε) :
    ∀ z, PrimalFeasible A b z → dot c x ≤ dot c z + ε := by
  intro z hz
  have := weak_duality A b y c z hz hy
  linarith

/-- Farkas infeasibility with `Aᵀy ≤ 0` and `bᵀy > 0`.
The runtime uses the negated witness, handled by `farkas_infeasible_kernel`. -/
theorem farkas_infeasible (A : I → J → ℚ) (b y : I → ℚ)
    (hcol : ∀ j, columnValue A y j ≤ 0) (hpos : 0 < dot y b) :
    ¬ ∃ x, PrimalFeasible A b x := by
  rintro ⟨x, hx⟩
  have h := weak_duality A b y (fun _ => 0) x hx hcol
  simp only [dot, zero_mul, Finset.sum_const_zero] at h
  change dot y b ≤ 0 at h
  linarith

/-- The kernel's Farkas convention: `Aᵀy ≥ 0` and `bᵀy < 0`. -/
theorem farkas_infeasible_kernel (A : I → J → ℚ) (b y : I → ℚ)
    (hcol : ∀ j, 0 ≤ columnValue A y j) (hneg : dot y b < 0) :
    ¬ ∃ x, PrimalFeasible A b x := by
  apply farkas_infeasible A b (fun i => -y i)
  · intro j
    have h := hcol j
    simpa [columnValue, Finset.sum_neg_distrib] using neg_nonpos.mpr h
  · simpa [dot, Finset.sum_neg_distrib] using neg_pos.mpr hneg

omit [Fintype I] in
theorem feasible_ray (A : I → J → ℚ) (b : I → ℚ) (x d : J → ℚ)
    (hx : PrimalFeasible A b x) (hd : ∀ j, 0 ≤ d j)
    (hnull : ∀ i, rowValue A d i = 0) (t : ℚ) (ht : 0 ≤ t) :
    PrimalFeasible A b (fun j => x j + t * d j) := by
  constructor
  · intro j
    exact add_nonneg (hx.1 j) (mul_nonneg ht (hd j))
  · intro i
    calc
      rowValue A (fun j => x j + t * d j) i =
          rowValue A x i + t * rowValue A d i := by
        simp only [rowValue, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = b i := by rw [hx.2 i, hnull i]; ring

theorem objective_along_ray (c x d : J → ℚ) (t : ℚ) :
    dot c (fun j => x j + t * d j) = dot c x + t * dot c d := by
  simp only [dot, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [Fintype I] in
/-- A feasible point and improving nonnegative null ray give an explicit point below any target. -/
theorem improving_ray_unbounded (A : I → J → ℚ) (b : I → ℚ) (c x d : J → ℚ)
    (hx : PrimalFeasible A b x) (hd : ∀ j, 0 ≤ d j)
    (hnull : ∀ i, rowValue A d i = 0) (himprove : dot c d < 0) :
    ∀ target : ℚ, ∃ z, PrimalFeasible A b z ∧ dot c z < target := by
  intro target
  let t : ℚ := (max 0 (dot c x - target) + 1) / (-dot c d)
  have hden : 0 < -dot c d := neg_pos.mpr himprove
  have hnum : 0 < max 0 (dot c x - target) + 1 := by
    have := le_max_left (0 : ℚ) (dot c x - target)
    linarith
  have ht : 0 ≤ t := le_of_lt (div_pos hnum hden)
  refine ⟨fun j => x j + t * d j, feasible_ray A b x d hx hd hnull t ht, ?_⟩
  rw [objective_along_ray]
  have hcancel : t * dot c d = -(max 0 (dot c x - target) + 1) := by
    dsimp [t]
    field_simp [ne_of_lt himprove]
  rw [hcancel]
  have := le_max_right (0 : ℚ) (dot c x - target)
  linarith

def appendColumn (A : I → J → ℚ) (a : I → ℚ) : I → Sum J Unit → ℚ :=
  fun i => Sum.elim (A i) (fun _ => a i)

def appendZero (x : J → ℚ) : Sum J Unit → ℚ := Sum.elim x (fun _ => 0)

def appendCost (c : J → ℚ) (cost : ℚ) : Sum J Unit → ℚ :=
  Sum.elim c (fun _ => cost)

omit [Fintype I] in
theorem append_zero_feasible (A : I → J → ℚ) (a b : I → ℚ) (x : J → ℚ)
    (hx : PrimalFeasible A b x) :
    PrimalFeasible (appendColumn A a) b (appendZero x) := by
  constructor
  · intro j
    cases j with
    | inl j => exact hx.1 j
    | inr u => exact le_rfl
  · intro i
    simpa [rowValue, appendColumn, appendZero, Fintype.sum_sum_type] using hx.2 i

omit [Fintype J] in
/-- Retaining the old dual after adding a column is valid exactly when its reduced cost is nonnegative. -/
theorem appended_dual_iff (A : I → J → ℚ) (a y : I → ℚ) (c : J → ℚ) (cost : ℚ) :
    DualFeasible (appendColumn A a) (appendCost c cost) y ↔
      DualFeasible A c y ∧ dot a y ≤ cost := by
  constructor
  · intro h
    exact ⟨fun j => h (Sum.inl j), h (Sum.inr ())⟩
  · rintro ⟨h, hnew⟩ j
    cases j with
    | inl j => exact h j
    | inr u => exact hnew

theorem appended_farkas (A : I → J → ℚ) (a b y : I → ℚ)
    (hcol : ∀ j, columnValue A y j ≤ 0) (hnew : dot a y ≤ 0)
    (hpos : 0 < dot y b) :
    ¬ ∃ x, PrimalFeasible (appendColumn A a) b x := by
  apply farkas_infeasible _ b y _ hpos
  intro j
  cases j with
  | inl j => exact hcol j
  | inr u => exact hnew

/-- The objective lattice converts a strict sub-quantum duality gap into exact integer optimality. -/
theorem lattice_gap_optimal (A : I → J → ℚ) (b y : I → ℚ) (c x : J → ℚ)
    (admissible : (J → ℚ) → Prop) (quantum : ℚ) (hq : 0 < quantum)
    (hcandidate : PrimalFeasible A b x) (hadmissible : admissible x)
    (hy : DualFeasible A c y) (kx : ℤ) (hxgrid : dot c x = (kx : ℚ) * quantum)
    (hgap : dot c x - dot y b < quantum)
    (hgrid : ∀ z, admissible z → ∃ k : ℤ, dot c z = (k : ℚ) * quantum) :
    PrimalFeasible A b x ∧ admissible x ∧
      ∀ z, PrimalFeasible A b z → admissible z → dot c x ≤ dot c z := by
  refine ⟨hcandidate, hadmissible, ?_⟩
  intro z hz hza
  obtain ⟨kz, hkz⟩ := hgrid z hza
  have hweak := weak_duality A b y c z hz hy
  have hk : kx ≤ kz := by
    by_contra hn
    have hstep : kz + 1 ≤ kx := by omega
    have hstepq : (kz : ℚ) + 1 ≤ (kx : ℚ) := by exact_mod_cast hstep
    have hmul := mul_le_mul_of_nonneg_right hstepq (le_of_lt hq)
    rw [hxgrid] at hgap
    rw [hkz] at hweak
    nlinarith
  rw [hxgrid, hkz]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (le_of_lt hq)

/-- A checked infeasibility certificate for `x = -1`, `x ≥ 0`. -/
theorem negative_mass_infeasible :
    ¬ ∃ x : Unit → ℚ, PrimalFeasible (fun _ _ : Unit => 1) (fun _ => -1) x := by
  apply farkas_infeasible_kernel (fun _ _ : Unit => 1) (fun _ => -1) (fun _ => 1)
  · intro j; norm_num [columnValue]
  · norm_num [dot]

/-- Dropping the new-column inequality can invalidate a previously valid Farkas certificate. -/
theorem new_column_can_restore_feasibility :
    ∃ x : Bool → ℚ, PrimalFeasible (fun (_ : Unit) j => if j then -1 else 1)
      (fun _ => -1) x := by
  refine ⟨fun j => if j then 1 else 0, ?_, ?_⟩
  · intro j; cases j <;> norm_num
  · intro i; norm_num [rowValue, Fintype.sum_bool]

end SemArb.World.LinearCertificates
