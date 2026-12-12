import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic

/-!
# Cell-geometry Wasserstein DRO for shared scalars with pre-comparison rounding

This module formalizes exact cell-geometry transport bounds over a nominal shared scalar
`x : ℚ` feeding coupled instruments with heterogeneous pre-comparison rounding rules and
comparators, restricted to an admissible support `adm : ℚ → Prop` **before** computing
transport distances.

**Scope boundary:** All results concern nominal scalar payoff partitions and admissible
Wasserstein-1 transport plans over a declared support `adm`. They neither modify hard
solvency `Γ` nor confer execution authority or publisher applicability.

Four core components are proved:

1. **Pre-comparison rounding, `LegRule`, and exact boundary pre-images (`RoundMode`, `Comparator`).**
   Formalizes `exact`, `floorGrid`, `ceilGrid`, `nearestHalfUp`, and `nearestHalfDown` on
   exact rationals, proving exact pre-image equivalences on grid boundaries, midpoint tie
   splitting (`half_tie_split_control`), and the live 5-decimal vs. 4-decimal XRP rounding-hole
   control (`xrp_rounding_hole_control`: `[0.77875, 0.778835)` pays `$0` on both bought sides,
   including `0.77880` and the lower endpoint `0.77875`, but excluding `0.778835`).

2. **Support-restricted reachable cells (`AdmissibleCell`, `Reachable`, `cellInfDist`).**
   Admissible support `adm` is intersected *before* computing cell reachability and transport
   distances. Controls prove:
   - on a discrete grid `{n / G}` (e.g. `G = 400` for 25bp Fed steps or `G = 100` for cents)
     with `x₀ = k / G`, flipping across `≥ k / G` costs exactly `1 / G` (attained, never `0`);
   - on the live XRP rounding hole from `x₀ = 0.77884`, the distance to the hole cell
     `(false, false)` is `5 / 1000000` (unattained) on unconstrained `ℚ`, versus `1 / 100000`
     (attained at `0.77883`) on the 5-decimal grid (`xrp_hole_distance_grid_vs_continuum`);
   - for coupled strikes `K₁ < K₂` on one shared scalar, the impossible cell `(false, true)`
     is unreachable (`AdmissibleCell = ∅`) under every `adm` (`coupled_strikes_unreachable_cell`).

3. **Separate `ρ = 0` identity, universal one-sided weak duality, open-boundary gap, and
   exact attainment / `ρ > 0` feasibility.**
   - At **`ρ = 0`**, `radius_zero_primal_exact` proves every feasible transport plan has
     cost `0` and keeps all positive mass at `src s`, yielding exact primal value
     `∑ s, w s * f (cellOf (src s))`.
   - For **all `ρ ≥ 0`**, `cell_dro_weak_duality` (payoff lower bound),
     `cell_dro_loss_upper_weak_duality` (loss upper bound), and
     `rational_cell_dro_lower_sound` (checkable `ℚ` witness corollary) prove one-sided
     conservative bounds over all admissible finite-support transport plans using only
     reachable cells and `cellInfDist` — requiring zero continuity or attainment premises.
   - **Open-boundary counterexample (`open_boundary_radius_zero_gap`):** With `x₀ = 0`,
     value `1` at `x ≤ 0` and `0` on the open cell `x > 0`, the open cell has infimal
     distance `0` (unattained at `0`), so at `ρ = 0` primal equals `1` while the infimal-
     distance dual gives `≤ 0` (strict gap `1`), whereas for every real `ρ > 0` an admissible
     transport plan achieves `0` and closes the gap.
   - **Attained-cell feasibility (`attained_split_plan_feasible`) and `ρ > 0` open-cell
     approximation (`strict_slack_reachable_plan_feasible`, `pos_radius_approx_cell_plan_feasible`):**
     Separates exact attainment (every split cell plan with attained witnesses and cost `≤ ρ`
     is realized exactly, including `ρ = 0`) from unattained open cells (every reachable split
     cell plan with cost `< ρ` is realized exactly, and at any `ρ > 0` with admissible sources,
     any budget-`ρ` reachable cell plan is approximated arbitrarily closely by actual
     `TransportPlan`s).

4. **Bounded-radius anti-concentration bound (`bounded_radius_anti_concentration` &
   `bounded_radius_density_transport_bound`).**
   Guarding boundary mass by `Reachable adm inEvent true` (never leaning on `sInf ∅ = 0`),
   bounds transported event probability for any ramp width `0 < d ≤ d₀` by
   `min 1 (empMass + boundaryMass d + ρ / d)` (preserving atoms explicitly), and specializes
   on a local density `boundaryMass d ≤ M_K * d` (`0 < d ≤ d₀`) to
   `min 1 (empMass + 2 * √(M_K * ρ))` when `√(ρ / M_K) ≤ d₀` and
   `min 1 (empMass + M_K * d₀ + ρ / d₀)` when `d₀ < √(ρ / M_K)`.
-/

set_option autoImplicit false

namespace SemArb.World.SettlementCells

open scoped BigOperators

/-! ## 1. Pre-comparison rounding, `LegRule`, and exact threshold pre-images -/

/-- Exact rational pre-comparison rounding rules on a positive grid `1 / M`. -/
inductive RoundMode where
  | exact
  | floorGrid (M : ℕ)
  | ceilGrid (M : ℕ)
  | nearestHalfUp (M : ℕ)
  | nearestHalfDown (M : ℕ)
  deriving DecidableEq

/-- Evaluate a rounding mode on an exact rational `x : ℚ`. -/
def roundVal : RoundMode → ℚ → ℚ
  | .exact, x => x
  | .floorGrid M, x => (⌊x * (M : ℚ)⌋ : ℚ) / (M : ℚ)
  | .ceilGrid M, x => (⌈x * (M : ℚ)⌉ : ℚ) / (M : ℚ)
  | .nearestHalfUp M, x => (⌊x * (M : ℚ) + (1 : ℚ) / 2⌋ : ℚ) / (M : ℚ)
  | .nearestHalfDown M, x => (⌈x * (M : ℚ) - (1 : ℚ) / 2⌉ : ℚ) / (M : ℚ)

/-- Exact threshold comparison after pre-comparison rounding. -/
inductive Comparator where
  | ge (K : ℚ)
  | gt (K : ℚ)
  | le (K : ℚ)
  | lt (K : ℚ)
  deriving DecidableEq

def evalComparator : Comparator → ℚ → Bool
  | .ge K, v => decide (K ≤ v)
  | .gt K, v => decide (K < v)
  | .le K, v => decide (v ≤ K)
  | .lt K, v => decide (v < K)

/-- One nominal scalar contract leg: pre-comparison rounding followed by a threshold comparator. -/
structure LegRule where
  mode : RoundMode
  comp : Comparator
  deriving DecidableEq

/-- Evaluate one leg rule on nominal shared scalar `x : ℚ`. -/
def evalLeg (r : LegRule) (x : ℚ) : Bool :=
  evalComparator r.comp (roundVal r.mode x)

/-- Joint settlement cell across `L` coupled legs driven by one nominal shared scalar `x : ℚ`. -/
def jointCell {L : ℕ} (legs : Fin L → LegRule) (x : ℚ) : Fin L → Bool :=
  fun i => evalLeg (legs i) x

/-- Exact pre-image equivalence for `nearestHalfUp M` against a grid strike `k / M`:
`round x ≥ k / M ↔ x ≥ (k - 1/2) / M`. -/
theorem nearestHalfUp_ge_iff {M : ℕ} (hM : 0 < M) (k : ℤ) (x : ℚ) :
    (k : ℚ) / (M : ℚ) ≤ roundVal (.nearestHalfUp M) x ↔
      ((k : ℚ) - (1 : ℚ) / 2) / (M : ℚ) ≤ x := by
  have hMq : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM
  unfold roundVal
  rw [div_le_div_iff_of_pos_right hMq, div_le_iff₀ hMq]
  constructor
  · intro h
    have hk : k ≤ ⌊x * (M : ℚ) + (1 : ℚ) / 2⌋ := by exact_mod_cast h
    have hle := Int.le_floor.mp hk
    linarith
  · intro h
    have hle : (k : ℚ) ≤ x * (M : ℚ) + (1 : ℚ) / 2 := by linarith
    have hk : k ≤ ⌊x * (M : ℚ) + (1 : ℚ) / 2⌋ := Int.le_floor.mpr hle
    exact_mod_cast hk

/-- Exact pre-image equivalence for `nearestHalfUp M` strict `<` against grid strike `k / M`:
`round x < k / M ↔ x < (k - 1/2) / M`. -/
theorem nearestHalfUp_lt_iff {M : ℕ} (hM : 0 < M) (k : ℤ) (x : ℚ) :
    roundVal (.nearestHalfUp M) x < (k : ℚ) / (M : ℚ) ↔
      x < ((k : ℚ) - (1 : ℚ) / 2) / (M : ℚ) := by
  rw [← not_le, ← not_le, nearestHalfUp_ge_iff hM k x]

/-- Exact pre-image equivalence for `nearestHalfDown M` against a grid strike `k / M`:
`round x ≤ k / M ↔ x ≤ (k + 1/2) / M`. -/
theorem nearestHalfDown_le_iff {M : ℕ} (hM : 0 < M) (k : ℤ) (x : ℚ) :
    roundVal (.nearestHalfDown M) x ≤ (k : ℚ) / (M : ℚ) ↔
      x ≤ ((k : ℚ) + (1 : ℚ) / 2) / (M : ℚ) := by
  have hMq : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM
  unfold roundVal
  rw [div_le_div_iff_of_pos_right hMq, le_div_iff₀ hMq]
  constructor
  · intro h
    have hk : ⌈x * (M : ℚ) - (1 : ℚ) / 2⌉ ≤ k := by exact_mod_cast h
    have hle := Int.ceil_le.mp hk
    linarith
  · intro h
    have hle : x * (M : ℚ) - (1 : ℚ) / 2 ≤ (k : ℚ) := by linarith
    have hk : ⌈x * (M : ℚ) - (1 : ℚ) / 2⌉ ≤ k := Int.ceil_le.mpr hle
    exact_mod_cast hk

/-- Exact pre-image equivalence for `nearestHalfDown M` strict `>` against grid strike `k / M`:
`k / M < round x ↔ (k + 1/2) / M < x`. -/
theorem nearestHalfDown_gt_iff {M : ℕ} (hM : 0 < M) (k : ℤ) (x : ℚ) :
    (k : ℚ) / (M : ℚ) < roundVal (.nearestHalfDown M) x ↔
      ((k : ℚ) + (1 : ℚ) / 2) / (M : ℚ) < x := by
  rw [← not_le, ← not_le, nearestHalfDown_le_iff hM k x]

/-- Exact pre-image equivalence for `floorGrid M` against a grid strike `k / M`:
`round x ≥ k / M ↔ x ≥ k / M`. -/
theorem floorGrid_ge_iff {M : ℕ} (hM : 0 < M) (k : ℤ) (x : ℚ) :
    (k : ℚ) / (M : ℚ) ≤ roundVal (.floorGrid M) x ↔ (k : ℚ) / (M : ℚ) ≤ x := by
  have hMq : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM
  unfold roundVal
  rw [div_le_div_iff_of_pos_right hMq, div_le_iff₀ hMq]
  constructor
  · intro h
    have hk : k ≤ ⌊x * (M : ℚ)⌋ := by exact_mod_cast h
    exact Int.le_floor.mp hk
  · intro h
    have hk : k ≤ ⌊x * (M : ℚ)⌋ := Int.le_floor.mpr h
    exact_mod_cast hk

/-- Exact pre-image equivalence for `ceilGrid M` against a grid strike `k / M`:
`round x ≤ k / M ↔ x ≤ k / M`. -/
theorem ceilGrid_le_iff {M : ℕ} (hM : 0 < M) (k : ℤ) (x : ℚ) :
    roundVal (.ceilGrid M) x ≤ (k : ℚ) / (M : ℚ) ↔ x ≤ (k : ℚ) / (M : ℚ) := by
  have hMq : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM
  unfold roundVal
  rw [div_le_div_iff_of_pos_right hMq, le_div_iff₀ hMq]
  constructor
  · intro h
    have hk : ⌈x * (M : ℚ)⌉ ≤ k := by exact_mod_cast h
    exact Int.ceil_le.mp hk
  · intro h
    have hk : ⌈x * (M : ℚ)⌉ ≤ k := Int.ceil_le.mpr h
    exact_mod_cast hk

/-- **Midpoint tie-breaking control (`half_tie_split_control`):**
At exact half-grid midpoint `x = (k - 1/2) / M`, `nearestHalfUp M` evaluates `≥ k / M` to `true`
while `nearestHalfDown M` evaluates `≥ k / M` to `false` (strictly `< k / M`). -/
theorem half_tie_split_control {M : ℕ} (hM : 0 < M) (k : ℤ) :
    let xMid : ℚ := ((k : ℚ) - (1 : ℚ) / 2) / (M : ℚ)
    let upLeg : LegRule := { mode := .nearestHalfUp M, comp := .ge ((k : ℚ) / (M : ℚ)) }
    let downLeg : LegRule := { mode := .nearestHalfDown M, comp := .ge ((k : ℚ) / (M : ℚ)) }
    evalLeg upLeg xMid = true ∧ evalLeg downLeg xMid = false := by
  intro xMid upLeg downLeg
  have hMq : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM
  constructor
  · unfold evalLeg evalComparator
    dsimp only [upLeg]
    rw [decide_eq_true_eq, nearestHalfUp_ge_iff hM k xMid]
  · unfold evalLeg evalComparator
    dsimp only [downLeg]
    rw [decide_eq_false_iff_not, not_le]
    have hle : roundVal (.nearestHalfDown M) xMid ≤ ((k - 1 : ℤ) : ℚ) / (M : ℚ) := by
      rw [nearestHalfDown_le_iff hM (k - 1) xMid]
      dsimp only [xMid]
      push_cast
      have hEq : (((k : ℚ) - 1) + (1 : ℚ) / 2) / (M : ℚ) = ((k : ℚ) - (1 : ℚ) / 2) / (M : ℚ) := by
        ring
      rw [hEq]
    have hlt : ((k - 1 : ℤ) : ℚ) / (M : ℚ) < (k : ℚ) / (M : ℚ) := by
      rw [div_lt_div_iff_of_pos_right hMq]
      push_cast
      linarith
    exact lt_of_le_of_lt hle hlt

/-- **Live XRP 5-decimal vs. 4-decimal rounding-hole control (`xrp_rounding_hole_control`).**
Under shared scalar `x` with PMUS 5-dec `nearestHalfUp 100000` (`≥ 0.77884`) and Kalshi 4-dec
`nearestHalfUp 10000` (`< 0.7788` for NO):
1. Both bought legs evaluate to `false` on the entire half-open interval `x ∈ [0.77875, 0.778835)`.
2. Concrete witness `x = 0.77880` lies inside the hole (`(false, false)`).
3. At exact left endpoint `x = 0.77875`, Kalshi rounds up to `0.7788` (`(false, false)`).
4. At exact right endpoint `x = 0.778835`, PMUS rounds up to `0.77884` (`(true, false)`). -/
def pmusXrpLeg : LegRule :=
  { mode := .nearestHalfUp 100000, comp := .ge ((77884 : ℚ) / 100000) }

def kalshiXrpNoLeg : LegRule :=
  { mode := .nearestHalfUp 10000, comp := .lt ((7788 : ℚ) / 10000) }

theorem pmusXrpLeg_eq_true_iff (x : ℚ) :
    evalLeg pmusXrpLeg x = true ↔ (778835 : ℚ) / 1000000 ≤ x := by
  unfold evalLeg evalComparator pmusXrpLeg
  rw [decide_eq_true_eq]
  have h := nearestHalfUp_ge_iff (M := 100000) (by omega) 77884 x
  have h1 : ((77884 : ℤ) : ℚ) / ((100000 : ℕ) : ℚ) = (77884 : ℚ) / 100000 := by norm_num
  have h2 : (((77884 : ℤ) : ℚ) - (1 : ℚ) / 2) / ((100000 : ℕ) : ℚ) =
      (778835 : ℚ) / 1000000 := by norm_num
  rw [h1, h2] at h
  exact h

theorem kalshiXrpNoLeg_eq_true_iff (x : ℚ) :
    evalLeg kalshiXrpNoLeg x = true ↔ x < (77875 : ℚ) / 100000 := by
  unfold evalLeg evalComparator kalshiXrpNoLeg
  rw [decide_eq_true_eq]
  have h := nearestHalfUp_lt_iff (M := 10000) (by omega) 7788 x
  have h1 : ((7788 : ℤ) : ℚ) / ((10000 : ℕ) : ℚ) = (7788 : ℚ) / 10000 := by norm_num
  have h2 : (((7788 : ℤ) : ℚ) - (1 : ℚ) / 2) / ((10000 : ℕ) : ℚ) =
      (77875 : ℚ) / 100000 := by norm_num
  rw [h1, h2] at h
  exact h

theorem xrp_rounding_hole_control :
    (∀ x : ℚ, (77875 : ℚ) / 100000 ≤ x → x < (778835 : ℚ) / 1000000 →
      evalLeg pmusXrpLeg x = false ∧ evalLeg kalshiXrpNoLeg x = false) ∧
    (evalLeg pmusXrpLeg ((77880 : ℚ) / 100000) = false ∧
      evalLeg kalshiXrpNoLeg ((77880 : ℚ) / 100000) = false) ∧
    (evalLeg pmusXrpLeg ((77875 : ℚ) / 100000) = false ∧
      evalLeg kalshiXrpNoLeg ((77875 : ℚ) / 100000) = false) ∧
    (evalLeg pmusXrpLeg ((778835 : ℚ) / 1000000) = true ∧
      evalLeg kalshiXrpNoLeg ((778835 : ℚ) / 1000000) = false) := by
  have hfalseP : ∀ x : ℚ, evalLeg pmusXrpLeg x = false ↔ x < (778835 : ℚ) / 1000000 := by
    intro x
    rw [Bool.eq_false_iff, ne_eq, pmusXrpLeg_eq_true_iff, not_le]
  have hfalseK : ∀ x : ℚ, evalLeg kalshiXrpNoLeg x = false ↔ (77875 : ℚ) / 100000 ≤ x := by
    intro x
    rw [Bool.eq_false_iff, ne_eq, kalshiXrpNoLeg_eq_true_iff, not_lt]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hlo hhi
    rw [hfalseP, hfalseK]
    exact ⟨hhi, hlo⟩
  · rw [hfalseP, hfalseK]; constructor <;> norm_num
  · rw [hfalseP, hfalseK]; constructor <;> norm_num
  · rw [pmusXrpLeg_eq_true_iff, hfalseK]; constructor <;> norm_num

/-! ## 2. Support-restricted reachable joint cells and cell distances -/

/-- Exact admissible fiber of joint cell `c` after restricting to `adm` *first*. -/
def AdmissibleCell {C : Type*} (adm : ℚ → Prop) (cellOf : ℚ → C) (c : C) : Set ℚ :=
  {x | adm x ∧ cellOf x = c}

/-- A cell `c` is reachable iff its admissible fiber is nonempty. -/
def Reachable {C : Type*} (adm : ℚ → Prop) (cellOf : ℚ → C) (c : C) : Prop :=
  (AdmissibleCell adm cellOf c).Nonempty

/-- Euclidean distance `|x - x₀|` on `ℚ` embedded in `ℝ`. -/
def scalarDist (x x₀ : ℚ) : ℝ :=
  |(x : ℝ) - (x₀ : ℝ)|

theorem scalarDist_nonneg (x x₀ : ℚ) : 0 ≤ scalarDist x x₀ :=
  abs_nonneg _

theorem scalarDist_eq_zero_iff (x x₀ : ℚ) : scalarDist x x₀ = 0 ↔ x = x₀ := by
  unfold scalarDist
  rw [abs_eq_zero, sub_eq_zero]
  exact_mod_cast Iff.rfl

/-- Exact infimal distance from source `x₀` to admissible cell `c` (restricted to `adm` first). -/
noncomputable def cellInfDist {C : Type*} (adm : ℚ → Prop) (cellOf : ℚ → C)
    (x₀ : ℚ) (c : C) : ℝ :=
  sInf ((fun x => scalarDist x x₀) '' AdmissibleCell adm cellOf c)

theorem cellInfDist_nonneg {C : Type*} (adm : ℚ → Prop) (cellOf : ℚ → C)
    (x₀ : ℚ) (c : C) : 0 ≤ cellInfDist adm cellOf x₀ c := by
  unfold cellInfDist
  apply Real.sInf_nonneg
  rintro _ ⟨x, _, rfl⟩
  exact scalarDist_nonneg x x₀

/-- Every admissible point in cell `c` upper-bounds `cellInfDist adm cellOf x₀ c`. -/
theorem cellInfDist_le_of_mem {C : Type*} {adm : ℚ → Prop} {cellOf : ℚ → C}
    {x₀ x : ℚ} {c : C} (hx : x ∈ AdmissibleCell adm cellOf c) :
    cellInfDist adm cellOf x₀ c ≤ scalarDist x x₀ := by
  unfold cellInfDist
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨y, _, rfl⟩
    exact scalarDist_nonneg y x₀
  · exact ⟨x, hx, rfl⟩

/-- If every point in `AdmissibleCell adm cellOf c` is at distance `≥ d` from `x₀`, and `c` is
reachable, then `d ≤ cellInfDist adm cellOf x₀ c`. -/
theorem le_cellInfDist_of_forall {C : Type*} {adm : ℚ → Prop} {cellOf : ℚ → C}
    {x₀ : ℚ} {c : C} {d : ℝ} (hreach : Reachable adm cellOf c)
    (hge : ∀ x ∈ AdmissibleCell adm cellOf c, d ≤ scalarDist x x₀) :
    d ≤ cellInfDist adm cellOf x₀ c := by
  unfold cellInfDist
  obtain ⟨x₁, hx₁⟩ := hreach
  have hne : ((fun x => scalarDist x x₀) '' AdmissibleCell adm cellOf c).Nonempty :=
    ⟨scalarDist x₁ x₀, x₁, hx₁, rfl⟩
  apply le_csInf hne
  rintro _ ⟨x, hx, rfl⟩
  exact hge x hx

/-- A cell's infimal distance from `x₀` is *attained* when some admissible point in `c`
actually achieves `scalarDist x x₀ = cellInfDist adm cellOf x₀ c`. -/
def CellDistAttained {C : Type*} (adm : ℚ → Prop) (cellOf : ℚ → C)
    (x₀ : ℚ) (c : C) : Prop :=
  ∃ x ∈ AdmissibleCell adm cellOf c, scalarDist x x₀ = cellInfDist adm cellOf x₀ c

theorem cellInfDist_self {C : Type*} {adm : ℚ → Prop} {cellOf : ℚ → C}
    {x₀ : ℚ} (hadm : adm x₀) :
    cellInfDist adm cellOf x₀ (cellOf x₀) = 0 ∧
      CellDistAttained adm cellOf x₀ (cellOf x₀) := by
  have hmem : x₀ ∈ AdmissibleCell adm cellOf (cellOf x₀) := ⟨hadm, rfl⟩
  have hle : cellInfDist adm cellOf x₀ (cellOf x₀) ≤ 0 := by
    have h := cellInfDist_le_of_mem (x₀ := x₀) hmem
    simpa [scalarDist] using h
  have h0 : cellInfDist adm cellOf x₀ (cellOf x₀) = 0 :=
    le_antisymm hle (cellInfDist_nonneg adm cellOf x₀ (cellOf x₀))
  exact ⟨h0, ⟨x₀, hmem, by rw [h0]; simp [scalarDist]⟩⟩

/-- **Discrete grid control (`grid_flip_positive_distance`):**
On a discrete grid `{n / G | n : ℤ}` (e.g. `G = 400` for 25bp Fed steps or `G = 100` for cents)
with comparator `≥ k / G` and `x₀ = k / G`, flipping to the opposite cell `false` (`x < k / G`)
costs exactly `1 / G` (strictly positive, never `0`!), attained at `(k - 1) / G`. -/
theorem grid_flip_positive_distance {G : ℕ} (hG : 0 < G) (k : ℤ) :
    let adm : ℚ → Prop := fun x => ∃ n : ℤ, x = (n : ℚ) / (G : ℚ)
    let cellOf : ℚ → Bool := fun x => decide ((k : ℚ) / (G : ℚ) ≤ x)
    let x₀ : ℚ := (k : ℚ) / (G : ℚ)
    Reachable adm cellOf false ∧
      cellInfDist adm cellOf x₀ false = (1 : ℝ) / (G : ℝ) ∧
      CellDistAttained adm cellOf x₀ false := by
  intro adm cellOf x₀
  have hGq : (0 : ℚ) < (G : ℚ) := by exact_mod_cast hG
  have hGr : (0 : ℝ) < (G : ℝ) := by exact_mod_cast hG
  let xPrev : ℚ := ((k - 1 : ℤ) : ℚ) / (G : ℚ)
  have hxPrev_mem : xPrev ∈ AdmissibleCell adm cellOf false := by
    refine ⟨⟨k - 1, rfl⟩, ?_⟩
    dsimp only [cellOf, xPrev]
    rw [decide_eq_false_iff_not, not_le, div_lt_div_iff_of_pos_right hGq]
    push_cast
    linarith
  have hreach : Reachable adm cellOf false := ⟨xPrev, hxPrev_mem⟩
  have hge : ∀ x ∈ AdmissibleCell adm cellOf false, (1 : ℝ) / (G : ℝ) ≤ scalarDist x x₀ := by
    rintro x ⟨⟨n, rfl⟩, hcell⟩
    dsimp only [cellOf] at hcell
    rw [decide_eq_false_iff_not, not_le, div_lt_div_iff_of_pos_right hGq] at hcell
    have hnk_int : n < k := by exact_mod_cast hcell
    have hnk_le : (n : ℝ) ≤ (k : ℝ) - 1 := by exact_mod_cast (show n ≤ k - 1 by omega)
    unfold scalarDist
    dsimp only [x₀]
    push_cast
    have hdiff : (n : ℝ) / (G : ℝ) - (k : ℝ) / (G : ℝ) = ((n : ℝ) - (k : ℝ)) / (G : ℝ) := by
      ring
    rw [hdiff, abs_div, abs_of_pos hGr, abs_of_nonpos (by linarith),
      div_le_div_iff_of_pos_right hGr]
    linarith
  have hprev_dist : scalarDist xPrev x₀ = (1 : ℝ) / (G : ℝ) := by
    unfold scalarDist
    dsimp only [xPrev, x₀]
    push_cast
    have hsub : ((k : ℝ) - 1) / (G : ℝ) - (k : ℝ) / (G : ℝ) = -(1 / (G : ℝ)) := by ring
    rw [hsub, abs_neg, abs_of_pos (div_pos one_pos hGr)]
  have hle : cellInfDist adm cellOf x₀ false ≤ (1 : ℝ) / (G : ℝ) := by
    rw [← hprev_dist]
    exact cellInfDist_le_of_mem hxPrev_mem
  have hdist_eq : cellInfDist adm cellOf x₀ false = (1 : ℝ) / (G : ℝ) :=
    le_antisymm hle (le_cellInfDist_of_forall hreach hge)
  exact ⟨hreach, hdist_eq, ⟨xPrev, hxPrev_mem, hprev_dist.trans hdist_eq.symm⟩⟩

/-- **Live XRP support-restriction & open-boundary distance control
(`xrp_hole_distance_grid_vs_continuum`):**
From `x₀ = 0.77884` to the joint rounding-hole cell `(false, false) = [0.77875, 0.778835)`:
1. On unconstrained `ℚ`, the infimal distance is `5 / 1000000` and is **unattained** (the right
   endpoint `0.778835` belongs to `(true, false)`).
2. On the 5-decimal grid `{n / 100000}`, the infimal distance is strictly larger (`1 / 100000`)
   and **attained** at `0.77883`. -/
theorem xrp_hole_distance_grid_vs_continuum :
    let cellOf : ℚ → Bool × Bool := fun x => (evalLeg pmusXrpLeg x, evalLeg kalshiXrpNoLeg x)
    let x₀ : ℚ := (77884 : ℚ) / 100000
    let admAll : ℚ → Prop := fun _ => True
    let adm5 : ℚ → Prop := fun x => ∃ n : ℤ, x = (n : ℚ) / 100000
    (cellInfDist admAll cellOf x₀ (false, false) = (5 : ℝ) / 1000000 ∧
      ¬ CellDistAttained admAll cellOf x₀ (false, false)) ∧
    (cellInfDist adm5 cellOf x₀ (false, false) = (1 : ℝ) / 100000 ∧
      CellDistAttained adm5 cellOf x₀ (false, false)) := by
  intro cellOf x₀ admAll adm5
  have hhole_iff : ∀ x : ℚ, cellOf x = (false, false) ↔
      (77875 : ℚ) / 100000 ≤ x ∧ x < (778835 : ℚ) / 1000000 := by
    intro x
    dsimp only [cellOf]
    rw [Prod.mk.injEq, Bool.eq_false_iff, Bool.eq_false_iff, ne_eq, ne_eq,
      pmusXrpLeg_eq_true_iff, kalshiXrpNoLeg_eq_true_iff, not_le, not_lt, and_comm]
  -- Witness `0.77883` is in the hole on both supports.
  have hx83_hole : cellOf ((77883 : ℚ) / 100000) = (false, false) :=
    (hhole_iff _).mpr ⟨by norm_num, by norm_num⟩
  constructor
  · -- Part 1: unconstrained `ℚ`, infimal distance `5 / 1000000`, unattained.
    have hreachAll : Reachable admAll cellOf (false, false) :=
      ⟨(77883 : ℚ) / 100000, ⟨trivial, hx83_hole⟩⟩
    have hgtAll : ∀ x ∈ AdmissibleCell admAll cellOf (false, false),
        (5 : ℝ) / 1000000 < scalarDist x x₀ := by
      rintro x ⟨_, hx⟩
      have ⟨_, hlt⟩ := (hhole_iff x).mp hx
      have hltR : (x : ℝ) < (778835 : ℝ) / 1000000 := by
        simpa using (Rat.cast_lt (K := ℝ).mpr hlt)
      unfold scalarDist
      dsimp only [x₀]
      push_cast
      rw [abs_of_neg (by linarith)]
      linarith
    have hgeAll : (5 : ℝ) / 1000000 ≤ cellInfDist admAll cellOf x₀ (false, false) :=
      le_cellInfDist_of_forall hreachAll fun x hx => le_of_lt (hgtAll x hx)
    have hleAll : cellInfDist admAll cellOf x₀ (false, false) ≤ (5 : ℝ) / 1000000 := by
      by_contra hlt
      have hgt : (5 : ℝ) / 1000000 < cellInfDist admAll cellOf x₀ (false, false) :=
        lt_of_not_ge hlt
      let ε : ℝ := min ((cellInfDist admAll cellOf x₀ (false, false) - (5 : ℝ) / 1000000) / 2)
        ((1 : ℝ) / 1000000)
      have hε_pos : 0 < ε := lt_min (by linarith) (by norm_num)
      obtain ⟨q, hq_pos, hq_lt⟩ := exists_rat_btwn hε_pos
      have hq_pos_q : (0 : ℚ) < q := by exact_mod_cast hq_pos
      have hq_le1 : q ≤ (1 : ℚ) / 1000000 := by
        have h1 : (q : ℝ) < (1 : ℝ) / 1000000 := lt_of_lt_of_le hq_lt (min_le_right _ _)
        have h1q : q < (1 : ℚ) / 1000000 := Rat.cast_lt (K := ℝ).mp (by simpa using h1)
        exact le_of_lt h1q
      let xq : ℚ := (778835 : ℚ) / 1000000 - q
      have hxq_mem : xq ∈ AdmissibleCell admAll cellOf (false, false) := by
        refine ⟨trivial, (hhole_iff xq).mpr ⟨?_, ?_⟩⟩
        · dsimp only [xq]; linarith
        · dsimp only [xq]; linarith
      have hdist_le : cellInfDist admAll cellOf x₀ (false, false) ≤ scalarDist xq x₀ :=
        cellInfDist_le_of_mem hxq_mem
      have hdist_eq : scalarDist xq x₀ = (5 : ℝ) / 1000000 + (q : ℝ) := by
        unfold scalarDist
        dsimp only [xq, x₀]
        push_cast
        rw [abs_of_neg (by linarith)]
        ring
      have hq_small : (q : ℝ) < (cellInfDist admAll cellOf x₀ (false, false) - (5 : ℝ) / 1000000) / 2 :=
        lt_of_lt_of_le hq_lt (min_le_left _ _)
      rw [hdist_eq] at hdist_le
      linarith
    have heqAll : cellInfDist admAll cellOf x₀ (false, false) = (5 : ℝ) / 1000000 :=
      le_antisymm hleAll hgeAll
    refine ⟨heqAll, ?_⟩
    rintro ⟨x, hx, hdist⟩
    have hstrict := hgtAll x hx
    rw [hdist, heqAll] at hstrict
    exact lt_irrefl _ hstrict
  · -- Part 2: 5-decimal grid, infimal distance `1 / 100000`, attained at `0.77883`.
    have hx83_mem : (77883 : ℚ) / 100000 ∈ AdmissibleCell adm5 cellOf (false, false) :=
      ⟨⟨77883, by norm_num⟩, hx83_hole⟩
    have hreach5 : Reachable adm5 cellOf (false, false) := ⟨(77883 : ℚ) / 100000, hx83_mem⟩
    have hge5 : ∀ x ∈ AdmissibleCell adm5 cellOf (false, false),
        (1 : ℝ) / 100000 ≤ scalarDist x x₀ := by
      rintro x ⟨⟨n, rfl⟩, hx⟩
      have ⟨_, hlt⟩ := (hhole_iff _).mp hx
      have hn_lt : (n : ℚ) < (778835 : ℚ) / 10 := by linarith
      have hn_int : n ≤ 77883 := by
        by_contra hnot
        have hge_int : (77884 : ℤ) ≤ n := by omega
        have hge_q : (77884 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hge_int
        linarith
      have hn_r : (n : ℝ) ≤ 77883 := by exact_mod_cast hn_int
      unfold scalarDist
      dsimp only [x₀]
      push_cast
      rw [abs_of_neg (by linarith)]
      linarith
    have hdist83 : scalarDist ((77883 : ℚ) / 100000) x₀ = (1 : ℝ) / 100000 := by
      unfold scalarDist
      dsimp only [x₀]
      push_cast
      norm_num
    have hle5 : cellInfDist adm5 cellOf x₀ (false, false) ≤ (1 : ℝ) / 100000 := by
      rw [← hdist83]
      exact cellInfDist_le_of_mem hx83_mem
    have heq5 : cellInfDist adm5 cellOf x₀ (false, false) = (1 : ℝ) / 100000 :=
      le_antisymm hle5 (le_cellInfDist_of_forall hreach5 hge5)
    exact ⟨heq5, ⟨(77883 : ℚ) / 100000, hx83_mem, hdist83.trans heq5.symm⟩⟩

/-- **Coupled multi-strike control (`coupled_strikes_unreachable_cell`):**
For two strikes `K₁ < K₂` on one shared scalar `x` (`cellOf x = (K₁ ≤ x, K₂ ≤ x)`),
the cell `(false, true)` is unreachable under *every* admissible support `adm`, so joint-cell
DRO evaluates only over the 3 reachable intervals and never permits independent leg flips. -/
theorem coupled_strikes_unreachable_cell (adm : ℚ → Prop) {K₁ K₂ : ℚ} (hK : K₁ < K₂) :
    let cellOf : ℚ → Bool × Bool := fun x => (decide (K₁ ≤ x), decide (K₂ ≤ x))
    ¬ Reachable adm cellOf (false, true) := by
  intro cellOf ⟨x, _, hcell⟩
  dsimp only [cellOf] at hcell
  have h1 : decide (K₁ ≤ x) = false := congrArg Prod.fst hcell
  have h2 : decide (K₂ ≤ x) = true := congrArg Prod.snd hcell
  rw [decide_eq_false_iff_not] at h1
  rw [decide_eq_true_eq] at h2
  linarith

/-! ## 3. Admissible finite-support transport plans, `ρ = 0`, weak duality, and open-boundary gap -/

/-- A finite-support admissible transport plan from reference scenarios `{(src s, w s)}_{s : Fin S}`
into admissible targets `dst s m ∈ adm` with mass `mass s m ≥ 0` summing to `w s` for each
scenario `s` and total Wasserstein-1 cost `≤ ρ`. -/
structure TransportPlan {S M : ℕ} (adm : ℚ → Prop)
    (src : Fin S → ℚ) (w : Fin S → ℝ) (ρ : ℝ) where
  dst : Fin S → Fin M → ℚ
  mass : Fin S → Fin M → ℝ
  dst_adm : ∀ s m, 0 < mass s m → adm (dst s m)
  mass_nonneg : ∀ s m, 0 ≤ mass s m
  mass_marginal : ∀ s, (∑ m : Fin M, mass s m) = w s
  cost_le : (∑ s : Fin S, ∑ m : Fin M, mass s m * scalarDist (dst s m) (src s)) ≤ ρ

/-- Expected value of a cell-determined function `f : C → ℝ` under a transport plan `π`. -/
def planExpectation {S M : ℕ} {C : Type*} {adm : ℚ → Prop}
    {src : Fin S → ℚ} {w : Fin S → ℝ} {ρ : ℝ}
    (cellOf : ℚ → C) (f : C → ℝ) (π : TransportPlan (M := M) adm src w ρ) : ℝ :=
  ∑ s : Fin S, ∑ m : Fin M, π.mass s m * f (cellOf (π.dst s m))

/-- **Separate `ρ = 0` exact primal identity (`radius_zero_primal_exact`):**
At transport radius `ρ = 0`, every positive-mass atom in an admissible transport plan must
stay at its source `dst s m = src s`, so the primal expectation is identically the exact
reference expectation `∑ s, w s * f (cellOf (src s))` — completely unaffected by open
neighboring cells at infimal distance `0`. -/
theorem radius_zero_primal_exact {S M : ℕ} {C : Type*} {adm : ℚ → Prop}
    {src : Fin S → ℚ} {w : Fin S → ℝ}
    (cellOf : ℚ → C) (f : C → ℝ) (π : TransportPlan (M := M) adm src w 0) :
    planExpectation cellOf f π = ∑ s : Fin S, w s * f (cellOf (src s)) := by
  have hterm_nn : ∀ s : Fin S, ∀ m : Fin M,
      0 ≤ π.mass s m * scalarDist (π.dst s m) (src s) :=
    fun s m => mul_nonneg (π.mass_nonneg s m) (scalarDist_nonneg _ _)
  have hsum_zero : (∑ s : Fin S, ∑ m : Fin M, π.mass s m * scalarDist (π.dst s m) (src s)) = 0 :=
    le_antisymm π.cost_le (Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun m _ => hterm_nn s m)
  have heach_zero : ∀ s : Fin S, ∀ m : Fin M,
      π.mass s m * scalarDist (π.dst s m) (src s) = 0 := by
    intro s m
    have hs0 : (∑ m' : Fin M, π.mass s m' * scalarDist (π.dst s m') (src s)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun s' _ =>
        Finset.sum_nonneg fun m' _ => hterm_nn s' m').mp hsum_zero s (Finset.mem_univ s)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun m' _ => hterm_nn s m').mp hs0 m (Finset.mem_univ m)
  unfold planExpectation
  apply Finset.sum_congr rfl
  intro s _
  have hrow : (∑ m : Fin M, π.mass s m * f (cellOf (π.dst s m))) =
      ∑ m : Fin M, π.mass s m * f (cellOf (src s)) := by
    apply Finset.sum_congr rfl
    intro m _
    rcases mul_eq_zero.mp (heach_zero s m) with hm0 | hd0
    · rw [hm0, zero_mul, zero_mul]
    · rw [(scalarDist_eq_zero_iff _ _).mp hd0]
  rw [hrow, ← Finset.sum_mul, π.mass_marginal s]

/-- **Universal one-sided cell-DRO weak duality (payoff lower bound, `cell_dro_weak_duality`):**
Requires NO continuity, NO attainment, and NO strong-duality assumption. For every `ρ ≥ 0`,
`λ ≥ 0`, and lower witnesses `v s` valid on every *reachable* cell `c`, `-λ * ρ + ∑ w_s v_s`
lower-bounds `planExpectation` across *every* admissible transport plan `π` of radius `≤ ρ`. -/
theorem cell_dro_weak_duality {S M : ℕ} {C : Type*} {adm : ℚ → Prop}
    {src : Fin S → ℚ} {w : Fin S → ℝ} {ρ : ℝ}
    (cellOf : ℚ → C) (cellVal : C → ℝ)
    (lam : ℝ) (hlam : 0 ≤ lam) (v : Fin S → ℝ)
    (hdual : ∀ s : Fin S, ∀ c : C, Reachable adm cellOf c →
      v s ≤ cellVal c + lam * cellInfDist adm cellOf (src s) c)
    (π : TransportPlan (M := M) adm src w ρ) :
    -lam * ρ + (∑ s : Fin S, w s * v s) ≤ planExpectation cellOf cellVal π := by
  have hpoint : ∀ s : Fin S, ∀ m : Fin M,
      π.mass s m * v s ≤
        π.mass s m * cellVal (cellOf (π.dst s m)) +
        lam * (π.mass s m * scalarDist (π.dst s m) (src s)) := by
    intro s m
    by_cases hm : π.mass s m = 0
    · simp [hm]
    · have hm_pos : 0 < π.mass s m := lt_of_le_of_ne (π.mass_nonneg s m) (Ne.symm hm)
      have hadm : adm (π.dst s m) := π.dst_adm s m hm_pos
      have hmem : π.dst s m ∈ AdmissibleCell adm cellOf (cellOf (π.dst s m)) := ⟨hadm, rfl⟩
      have hreach : Reachable adm cellOf (cellOf (π.dst s m)) := ⟨π.dst s m, hmem⟩
      have hdist_le : cellInfDist adm cellOf (src s) (cellOf (π.dst s m)) ≤
          scalarDist (π.dst s m) (src s) := cellInfDist_le_of_mem hmem
      have hd := hdual s (cellOf (π.dst s m)) hreach
      have hmul_dist : lam * cellInfDist adm cellOf (src s) (cellOf (π.dst s m)) ≤
          lam * scalarDist (π.dst s m) (src s) := mul_le_mul_of_nonneg_left hdist_le hlam
      have hineq : v s ≤ cellVal (cellOf (π.dst s m)) + lam * scalarDist (π.dst s m) (src s) := by
        linarith
      have hmul := mul_le_mul_of_nonneg_left hineq (le_of_lt hm_pos)
      linarith
  have hsum : (∑ s : Fin S, ∑ m : Fin M, π.mass s m * v s) ≤
      (∑ s : Fin S, ∑ m : Fin M, π.mass s m * cellVal (cellOf (π.dst s m))) +
      lam * (∑ s : Fin S, ∑ m : Fin M, π.mass s m * scalarDist (π.dst s m) (src s)) := by
    calc
      ∑ s : Fin S, ∑ m : Fin M, π.mass s m * v s
          ≤ ∑ s : Fin S, ∑ m : Fin M,
              (π.mass s m * cellVal (cellOf (π.dst s m)) +
                lam * (π.mass s m * scalarDist (π.dst s m) (src s))) :=
            Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun m _ => hpoint s m
      _ = (∑ s : Fin S, ∑ m : Fin M, π.mass s m * cellVal (cellOf (π.dst s m))) +
          lam * (∑ s : Fin S, ∑ m : Fin M, π.mass s m * scalarDist (π.dst s m) (src s)) := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hlhs : (∑ s : Fin S, ∑ m : Fin M, π.mass s m * v s) = ∑ s : Fin S, w s * v s := by
    apply Finset.sum_congr rfl
    intro s _
    rw [← Finset.sum_mul, π.mass_marginal s]
  have hcost : lam * (∑ s : Fin S, ∑ m : Fin M, π.mass s m * scalarDist (π.dst s m) (src s)) ≤
      lam * ρ := mul_le_mul_of_nonneg_left π.cost_le hlam
  unfold planExpectation
  linarith

/-- **Symmetric one-sided weak duality (loss upper bound, `cell_dro_loss_upper_weak_duality`):**
For every `ρ ≥ 0`, `λ ≥ 0`, and upper witnesses `u s` satisfying `cellLoss c - λ * cellInfDist ≤ u s`
on every reachable cell `c`, `planExpectation cellOf cellLoss π ≤ λ * ρ + ∑ w_s u_s`. -/
theorem cell_dro_loss_upper_weak_duality {S M : ℕ} {C : Type*} {adm : ℚ → Prop}
    {src : Fin S → ℚ} {w : Fin S → ℝ} {ρ : ℝ}
    (cellOf : ℚ → C) (cellLoss : C → ℝ)
    (lam : ℝ) (hlam : 0 ≤ lam) (u : Fin S → ℝ)
    (hdual : ∀ s : Fin S, ∀ c : C, Reachable adm cellOf c →
      cellLoss c - lam * cellInfDist adm cellOf (src s) c ≤ u s)
    (π : TransportPlan (M := M) adm src w ρ) :
    planExpectation cellOf cellLoss π ≤ lam * ρ + ∑ s : Fin S, w s * u s := by
  have h := cell_dro_weak_duality cellOf (fun c => -cellLoss c) lam hlam (fun s => -u s)
    (fun s c hreach => by linarith [hdual s c hreach]) π
  have hneg_exp : planExpectation cellOf (fun c => -cellLoss c) π =
      -planExpectation cellOf cellLoss π := by
    unfold planExpectation
    simp [mul_neg]
  have hneg_u : (∑ s : Fin S, w s * -u s) = -∑ s : Fin S, w s * u s := by
    simp [mul_neg]
  linarith

/-- **Checkable rational-witness cell-DRO corollary (`rational_cell_dro_lower_sound`):**
When an exact rational certificate supplies `lam : ℚ ≥ 0`, rational cell-distance lower
bounds `dLb s c ≤ |x - src s|` for all `x ∈ AdmissibleCell adm cellOf c`, and rational
inequalities `v s ≤ cellVal c + lam * dLb s c` on every reachable cell `c`, the rational
dual value `-lam * ρ + ∑ w_s v_s` certifies a sound lower bound across all admissible plans. -/
theorem rational_cell_dro_lower_sound {S M : ℕ} {C : Type*} {adm : ℚ → Prop}
    {src : Fin S → ℚ} {w : Fin S → ℚ} {ρ : ℚ}
    (cellOf : ℚ → C) (cellVal : C → ℚ)
    (lam : ℚ) (hlam : 0 ≤ lam) (v : Fin S → ℚ) (dLb : Fin S → C → ℚ)
    (hd_valid : ∀ s : Fin S, ∀ c : C, ∀ x ∈ AdmissibleCell adm cellOf c,
      (dLb s c : ℝ) ≤ scalarDist x (src s))
    (hcert : ∀ s : Fin S, ∀ c : C, Reachable adm cellOf c →
      v s ≤ cellVal c + lam * dLb s c)
    (π : TransportPlan (M := M) adm src (fun s => (w s : ℝ)) (ρ : ℝ)) :
    ((-lam * ρ + ∑ s : Fin S, w s * v s : ℚ) : ℝ) ≤
      planExpectation cellOf (fun c => (cellVal c : ℝ)) π := by
  have hcast : ((-lam * ρ + ∑ s : Fin S, w s * v s : ℚ) : ℝ) =
      -(lam : ℝ) * (ρ : ℝ) + ∑ s : Fin S, (w s : ℝ) * (v s : ℝ) := by
    push_cast; rfl
  rw [hcast]
  apply cell_dro_weak_duality cellOf (fun c => (cellVal c : ℝ)) (lam : ℝ)
    (by exact_mod_cast hlam) (fun s => (v s : ℝ)) _ π
  intro s c hreach
  have hlamR : (0 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam
  have hd_inf : (dLb s c : ℝ) ≤ cellInfDist adm cellOf (src s) c :=
    le_cellInfDist_of_forall hreach (hd_valid s c)
  have hcR : (v s : ℝ) ≤ (cellVal c : ℝ) + (lam : ℝ) * (dLb s c : ℝ) := by
    exact_mod_cast hcert s c hreach
  have hmul_inf : (lam : ℝ) * (dLb s c : ℝ) ≤ (lam : ℝ) * cellInfDist adm cellOf (src s) c :=
    mul_le_mul_of_nonneg_left hd_inf hlamR
  linarith

/-- **Open-boundary radius-zero counterexample (`open_boundary_radius_zero_gap`):**
With `adm = True`, source `x₀ = 0`, cell `false = {x ≤ 0}` having value `1`, and open cell
`true = {x > 0}` having value `0`:
1. The open cell `true` is `Reachable`, has `cellInfDist = 0`, yet `0` is NOT in it (`¬ CellDistAttained`).
2. At `ρ = 0`, every feasible transport plan has exact expectation **`1`**, whereas for EVERY
   `λ ≥ 0` the infimal-distance dual gives at most **`0`** (strict duality gap `0 < 1`!).
3. At EVERY real `ρ > 0`, a feasible admissible transport plan achieves value **`0`**, closing
   the gap for all `ρ > 0`. -/
theorem open_boundary_radius_zero_gap :
    let adm : ℚ → Prop := fun _ => True
    let cellOf : ℚ → Bool := fun x => decide (0 < x)
    let val : Bool → ℝ := fun c => if c then 0 else 1
    let src : Fin 1 → ℚ := fun _ => 0
    let w : Fin 1 → ℝ := fun _ => 1
    Reachable adm cellOf true ∧
      cellInfDist adm cellOf 0 true = 0 ∧
      ¬ CellDistAttained adm cellOf 0 true ∧
      (∀ (M : ℕ) (π : TransportPlan (M := M) adm src w 0), planExpectation cellOf val π = 1) ∧
      (∀ (lam v : ℝ), 0 ≤ lam →
        (∀ c : Bool, Reachable adm cellOf c → v ≤ val c + lam * cellInfDist adm cellOf 0 c) →
        -lam * 0 + 1 * v ≤ 0) ∧
      (∀ ρ : ℝ, 0 < ρ →
        ∃ π : TransportPlan (M := 1) adm src w ρ, planExpectation cellOf val π = 0) := by
  intro adm cellOf val src w
  have hreach : Reachable adm cellOf true := ⟨1, ⟨trivial, by decide⟩⟩
  have hinf0 : cellInfDist adm cellOf 0 true = 0 := by
    apply le_antisymm _ (cellInfDist_nonneg adm cellOf 0 true)
    by_contra hpos
    have hgt : 0 < cellInfDist adm cellOf 0 true := lt_of_not_ge hpos
    obtain ⟨q, hq_pos, hq_lt⟩ := exists_rat_btwn hgt
    have hq_pos_q : (0 : ℚ) < q := by exact_mod_cast hq_pos
    have hmem : q ∈ AdmissibleCell adm cellOf true := ⟨trivial, decide_eq_true hq_pos_q⟩
    have hle := cellInfDist_le_of_mem (x₀ := 0) hmem
    have hdist : scalarDist q 0 = (q : ℝ) := by
      unfold scalarDist; simp [abs_of_pos hq_pos]
    linarith
  have hnot_att : ¬ CellDistAttained adm cellOf 0 true := by
    rintro ⟨x, ⟨_, hcell⟩, hdist⟩
    rw [hinf0] at hdist
    have hx0 : x = 0 := (scalarDist_eq_zero_iff x 0).mp hdist
    subst hx0
    simp [cellOf] at hcell
  refine ⟨hreach, hinf0, hnot_att, ?_, ?_, ?_⟩
  · intro M π
    rw [radius_zero_primal_exact cellOf val π]
    simp [src, w, cellOf, val]
  · intro lam v _ hdual
    have ht := hdual true hreach
    rw [hinf0, mul_zero, add_zero] at ht
    simp only [val, ↓reduceIte] at ht
    linarith
  · intro ρ hρ
    obtain ⟨q, hq_pos, hq_lt⟩ := exists_rat_btwn hρ
    have hq_pos_q : (0 : ℚ) < q := by exact_mod_cast hq_pos
    let π : TransportPlan (M := 1) adm src w ρ :=
      { dst := fun _ _ => q
        mass := fun _ _ => 1
        dst_adm := fun _ _ _ => trivial
        mass_nonneg := fun _ _ => zero_le_one
        mass_marginal := fun _ => by simp [w]
        cost_le := by
          simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul,
            src, scalarDist, Rat.cast_zero, sub_zero]
          rw [abs_of_pos hq_pos]
          exact le_of_lt hq_lt }
    refine ⟨π, ?_⟩
    unfold planExpectation
    simp [π, cellOf, val, hq_pos_q]

/-- **Attained-cell split-plan feasibility (`attained_split_plan_feasible`):**
When every positively weighted destination cell `targetCell s m` has an *attained* admissible
witness (for instance on any discrete cent/25bp/5-dec grid or closed cell), and weighted
attained distance is `≤ ρ` (even at tight budget `= ρ`, including `ρ = 0`), there exists an
actual admissible `TransportPlan` realizing the exact split expectation
`∑ s, ∑ m, mass s m * cellVal (targetCell s m)`. -/
theorem attained_split_plan_feasible {S M : ℕ} {C : Type*} {adm : ℚ → Prop}
    {src : Fin S → ℚ} {w : Fin S → ℝ} {ρ : ℝ}
    (cellOf : ℚ → C) (cellVal : C → ℝ)
    (targetCell : Fin S → Fin M → C)
    (mass : Fin S → Fin M → ℝ)
    (hmass_nn : ∀ s m, 0 ≤ mass s m)
    (hmass_marg : ∀ s, (∑ m : Fin M, mass s m) = w s)
    (hatt : ∀ s m, 0 < mass s m → CellDistAttained adm cellOf (src s) (targetCell s m))
    (hbudget : (∑ s : Fin S, ∑ m : Fin M,
      mass s m * cellInfDist adm cellOf (src s) (targetCell s m)) ≤ ρ) :
    ∃ π : TransportPlan (M := M) adm src w ρ,
      planExpectation cellOf cellVal π =
        ∑ s : Fin S, ∑ m : Fin M, mass s m * cellVal (targetCell s m) := by
  classical
  have hex : ∀ s m, ∃ y : ℚ, 0 < mass s m →
      y ∈ AdmissibleCell adm cellOf (targetCell s m) ∧
      scalarDist y (src s) = cellInfDist adm cellOf (src s) (targetCell s m) := by
    intro s m
    by_cases hpos : 0 < mass s m
    · obtain ⟨y, hy_mem, hy_dist⟩ := hatt s m hpos
      exact ⟨y, fun _ => ⟨hy_mem, hy_dist⟩⟩
    · exact ⟨src s, fun h => False.elim (hpos h)⟩
  choose y hy using hex
  let π : TransportPlan (M := M) adm src w ρ :=
    { dst := y
      mass := mass
      dst_adm := fun s m hpos => (hy s m hpos).1.1
      mass_nonneg := hmass_nn
      mass_marginal := hmass_marg
      cost_le := by
        have hEq : (∑ s : Fin S, ∑ m : Fin M, mass s m * scalarDist (y s m) (src s)) =
            ∑ s : Fin S, ∑ m : Fin M,
              mass s m * cellInfDist adm cellOf (src s) (targetCell s m) := by
          apply Finset.sum_congr rfl; intro s _
          apply Finset.sum_congr rfl; intro m _
          by_cases hpos : 0 < mass s m
          · rw [(hy s m hpos).2]
          · have hm0 : mass s m = 0 := le_antisymm (le_of_not_gt hpos) (hmass_nn s m)
            simp [hm0]
        rw [hEq]
        exact hbudget }
  refine ⟨π, ?_⟩
  unfold planExpectation
  apply Finset.sum_congr rfl; intro s _
  apply Finset.sum_congr rfl; intro m _
  by_cases hpos : 0 < mass s m
  · dsimp only [π]
    rw [(hy s m hpos).1.2]
  · have hm0 : mass s m = 0 := le_antisymm (le_of_not_gt hpos) (hmass_nn s m)
    dsimp only [π]
    simp [hm0]

/-- **Strict-slack reachable-plan feasibility (`strict_slack_reachable_plan_feasible`):**
Even when target cells are **unattained open sets**, any reachable split cell-level plan whose
infimal transport cost is *strictly* below `ρ` is realized *exactly* by an actual admissible
`TransportPlan` of cost `≤ ρ`. -/
theorem strict_slack_reachable_plan_feasible {S M : ℕ} {C : Type*} {adm : ℚ → Prop}
    {src : Fin S → ℚ} {w : Fin S → ℝ} {ρ : ℝ}
    (cellOf : ℚ → C) (cellVal : C → ℝ)
    (targetCell : Fin S → Fin M → C)
    (mass : Fin S → Fin M → ℝ)
    (hmass_nn : ∀ s m, 0 ≤ mass s m)
    (hmass_marg : ∀ s, (∑ m : Fin M, mass s m) = w s)
    (hreach : ∀ s m, 0 < mass s m → Reachable adm cellOf (targetCell s m))
    (hbudget_lt : (∑ s : Fin S, ∑ m : Fin M,
      mass s m * cellInfDist adm cellOf (src s) (targetCell s m)) < ρ) :
    ∃ π : TransportPlan (M := M) adm src w ρ,
      planExpectation cellOf cellVal π =
        ∑ s : Fin S, ∑ m : Fin M, mass s m * cellVal (targetCell s m) := by
  classical
  let slack : ℝ := ρ - ∑ s : Fin S, ∑ m : Fin M,
    mass s m * cellInfDist adm cellOf (src s) (targetCell s m)
  have hslack_pos : 0 < slack := sub_pos.mpr hbudget_lt
  let totalW : ℝ := ∑ s : Fin S, ∑ m : Fin M, mass s m
  have htotalW_nn : 0 ≤ totalW :=
    Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun m _ => hmass_nn s m
  have hex : ∀ s m, ∃ y : ℚ, 0 < mass s m →
      y ∈ AdmissibleCell adm cellOf (targetCell s m) ∧
      scalarDist y (src s) ≤
        cellInfDist adm cellOf (src s) (targetCell s m) + slack / (totalW + 1) := by
    intro s m
    by_cases hpos : 0 < mass s m
    · have hstep_pos : 0 < slack / (totalW + 1) := div_pos hslack_pos (by linarith)
      obtain ⟨x₁, hx₁⟩ := hreach s m hpos
      have hne : ((fun x => scalarDist x (src s)) ''
          AdmissibleCell adm cellOf (targetCell s m)).Nonempty :=
        ⟨scalarDist x₁ (src s), x₁, hx₁, rfl⟩
      have hlt : cellInfDist adm cellOf (src s) (targetCell s m) <
          cellInfDist adm cellOf (src s) (targetCell s m) + slack / (totalW + 1) := by linarith
      obtain ⟨_, ⟨y, hy_mem, rfl⟩, hy_lt⟩ := exists_lt_of_csInf_lt hne hlt
      exact ⟨y, fun _ => ⟨hy_mem, le_of_lt hy_lt⟩⟩
    · exact ⟨src s, fun h => False.elim (hpos h)⟩
  choose y hy using hex
  let π : TransportPlan (M := M) adm src w ρ :=
    { dst := y
      mass := mass
      dst_adm := fun s m hpos => (hy s m hpos).1.1
      mass_nonneg := hmass_nn
      mass_marginal := hmass_marg
      cost_le := by
        have hsum_le : (∑ s : Fin S, ∑ m : Fin M, mass s m * scalarDist (y s m) (src s)) ≤
            (∑ s : Fin S, ∑ m : Fin M,
              mass s m * cellInfDist adm cellOf (src s) (targetCell s m)) +
            totalW * (slack / (totalW + 1)) := by
          calc
            ∑ s : Fin S, ∑ m : Fin M, mass s m * scalarDist (y s m) (src s)
                ≤ ∑ s : Fin S, ∑ m : Fin M,
                    (mass s m * cellInfDist adm cellOf (src s) (targetCell s m) +
                      mass s m * (slack / (totalW + 1))) := by
                  apply Finset.sum_le_sum; intro s _
                  apply Finset.sum_le_sum; intro m _
                  by_cases hpos : 0 < mass s m
                  · have hd := (hy s m hpos).2
                    have hmul := mul_le_mul_of_nonneg_left hd (le_of_lt hpos)
                    linarith
                  · have hm0 : mass s m = 0 := le_antisymm (le_of_not_gt hpos) (hmass_nn s m)
                    simp [hm0]
            _ = (∑ s : Fin S, ∑ m : Fin M,
                  mass s m * cellInfDist adm cellOf (src s) (targetCell s m)) +
                totalW * (slack / (totalW + 1)) := by
                  simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul]
                  rfl
        have hfrac : totalW * (slack / (totalW + 1)) ≤ slack := by
          have hden : 0 < totalW + 1 := by linarith
          rw [mul_div_assoc', div_le_iff₀ hden]
          nlinarith
        dsimp only [slack] at hfrac
        linarith }
  refine ⟨π, ?_⟩
  unfold planExpectation
  apply Finset.sum_congr rfl; intro s _
  apply Finset.sum_congr rfl; intro m _
  by_cases hpos : 0 < mass s m
  · dsimp only [π]
    rw [(hy s m hpos).1.2]
  · have hm0 : mass s m = 0 := le_antisymm (le_of_not_gt hpos) (hmass_nn s m)
    dsimp only [π]
    simp [hm0]

/-- **Positive-radius approximation of arbitrary reachable cell plans
(`pos_radius_approx_cell_plan_feasible`):**
For ANY `ρ > 0`, admissible reference sources, and ANY reachable split cell-level plan with
infimal cost `≤ ρ` (even at tight budget `= ρ` into unattained open cells!), convexly blending
`(1 - t)` of the cell plan with `t` of stay-put for any `t ∈ (0, 1)` produces an actual
admissible `TransportPlan` of cost `≤ ρ` whose expectation is exactly
`(1 - t) * targetVal + t * stayVal`. Thus for `ρ > 0` the primal infimum over admissible
`TransportPlan`s matches the cell-level LP infimum — pinning `ρ = 0` as the sole open-boundary
discontinuity. -/
theorem pos_radius_approx_cell_plan_feasible {S M : ℕ} {C : Type*} {adm : ℚ → Prop}
    {src : Fin S → ℚ} {w : Fin S → ℝ} {ρ t : ℝ}
    (cellOf : ℚ → C) (cellVal : C → ℝ)
    (hρ : 0 < ρ) (ht0 : 0 < t) (ht1 : t < 1)
    (hsrc_adm : ∀ s, 0 < w s → adm (src s))
    (targetCell : Fin S → Fin M → C)
    (mass : Fin S → Fin M → ℝ)
    (hmass_nn : ∀ s m, 0 ≤ mass s m)
    (hmass_marg : ∀ s, (∑ m : Fin M, mass s m) = w s)
    (hreach : ∀ s m, 0 < mass s m → Reachable adm cellOf (targetCell s m))
    (hbudget : (∑ s : Fin S, ∑ m : Fin M,
      mass s m * cellInfDist adm cellOf (src s) (targetCell s m)) ≤ ρ) :
    ∃ π : TransportPlan (M := M + 1) adm src w ρ,
      planExpectation cellOf cellVal π =
        (1 - t) * (∑ s : Fin S, ∑ m : Fin M, mass s m * cellVal (targetCell s m)) +
        t * (∑ s : Fin S, w s * cellVal (cellOf (src s))) := by
  let targetExt : Fin S → Fin (M + 1) → C := fun s j =>
    Fin.lastCases (cellOf (src s)) (fun m => targetCell s m) j
  let massExt : Fin S → Fin (M + 1) → ℝ := fun s j =>
    Fin.lastCases (t * w s) (fun m => (1 - t) * mass s m) j
  have hw_nn : ∀ s, 0 ≤ w s := fun s => by
    rw [← hmass_marg s]; exact Finset.sum_nonneg fun m _ => hmass_nn s m
  have hmassExt_nn : ∀ s j, 0 ≤ massExt s j := by
    intro s j
    refine Fin.lastCases ?_ ?_ j
    · simp only [massExt, Fin.lastCases_last]
      exact mul_nonneg (le_of_lt ht0) (hw_nn s)
    · intro m
      simp only [massExt, Fin.lastCases_castSucc]
      exact mul_nonneg (by linarith) (hmass_nn s m)
  have hmassExt_marg : ∀ s, (∑ j : Fin (M + 1), massExt s j) = w s := by
    intro s
    rw [Fin.sum_univ_castSucc]
    simp only [massExt, Fin.lastCases_castSucc, Fin.lastCases_last, ← Finset.mul_sum,
      hmass_marg s]
    ring
  have hreachExt : ∀ s j, 0 < massExt s j → Reachable adm cellOf (targetExt s j) := by
    intro s j
    refine Fin.lastCases ?_ ?_ j
    · intro hpos
      simp only [massExt, Fin.lastCases_last] at hpos
      have hws : 0 < w s := by nlinarith
      simp only [targetExt, Fin.lastCases_last]
      exact ⟨src s, hsrc_adm s hws, rfl⟩
    · intro m hpos
      simp only [massExt, Fin.lastCases_castSucc] at hpos
      have hmpos : 0 < mass s m := by nlinarith
      simp only [targetExt, Fin.lastCases_castSucc]
      exact hreach s m hmpos
  have hcostExt_eq : (∑ s : Fin S, ∑ j : Fin (M + 1),
        massExt s j * cellInfDist adm cellOf (src s) (targetExt s j)) =
      (1 - t) * (∑ s : Fin S, ∑ m : Fin M,
        mass s m * cellInfDist adm cellOf (src s) (targetCell s m)) := by
    have hrow : ∀ s : Fin S, (∑ j : Fin (M + 1),
          massExt s j * cellInfDist adm cellOf (src s) (targetExt s j)) =
        (1 - t) * (∑ m : Fin M, mass s m * cellInfDist adm cellOf (src s) (targetCell s m)) := by
      intro s
      rw [Fin.sum_univ_castSucc]
      simp only [massExt, targetExt, Fin.lastCases_castSucc, Fin.lastCases_last]
      have hlast : (t * w s) * cellInfDist adm cellOf (src s) (cellOf (src s)) = 0 := by
        by_cases hws : 0 < w s
        · rw [(cellInfDist_self (cellOf := cellOf) (hsrc_adm s hws)).1, mul_zero]
        · have hw0 : w s = 0 := le_antisymm (le_of_not_gt hws) (hw_nn s)
          simp [hw0]
      rw [hlast, add_zero, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro m _; ring
    simp_rw [hrow, ← Finset.mul_sum]
  have hbudget_lt : (∑ s : Fin S, ∑ j : Fin (M + 1),
        massExt s j * cellInfDist adm cellOf (src s) (targetExt s j)) < ρ := by
    rw [hcostExt_eq]
    have hcost_nn : 0 ≤ ∑ s : Fin S, ∑ m : Fin M,
        mass s m * cellInfDist adm cellOf (src s) (targetCell s m) :=
      Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun m _ =>
        mul_nonneg (hmass_nn s m) (cellInfDist_nonneg _ _ _ _)
    nlinarith
  obtain ⟨π, hπ⟩ := strict_slack_reachable_plan_feasible cellOf cellVal targetExt massExt
    hmassExt_nn hmassExt_marg hreachExt hbudget_lt
  refine ⟨π, ?_⟩
  rw [hπ]
  have hval : (∑ s : Fin S, ∑ j : Fin (M + 1), massExt s j * cellVal (targetExt s j)) =
      (1 - t) * (∑ s : Fin S, ∑ m : Fin M, mass s m * cellVal (targetCell s m)) +
      t * (∑ s : Fin S, w s * cellVal (cellOf (src s))) := by
    have hrow : ∀ s : Fin S, (∑ j : Fin (M + 1), massExt s j * cellVal (targetExt s j)) =
        (1 - t) * (∑ m : Fin M, mass s m * cellVal (targetCell s m)) +
        t * (w s * cellVal (cellOf (src s))) := by
      intro s
      rw [Fin.sum_univ_castSucc]
      simp only [massExt, targetExt, Fin.lastCases_castSucc, Fin.lastCases_last, Finset.mul_sum]
      have h1 : (∑ m : Fin M, (1 - t) * mass s m * cellVal (targetCell s m)) =
          ∑ m : Fin M, (1 - t) * (mass s m * cellVal (targetCell s m)) :=
        Finset.sum_congr rfl fun m _ => by ring
      rw [h1]
      ring
    simp_rw [hrow, Finset.sum_add_distrib, ← Finset.mul_sum]
  exact hval

/-! ## 4. Bounded-radius anti-concentration bound (preserving atoms and finite `d₀`) -/

open Classical in
/-- Empirical boundary mass of non-event reference scenarios strictly within distance `d` of an
admissible point in `inEvent = true` (explicitly guarded by `Reachable adm inEvent true` so
impossible events never inherit `sInf ∅ = 0`). -/
noncomputable def eventBoundaryMass {S : ℕ} (adm : ℚ → Prop) (inEvent : ℚ → Bool)
    (src : Fin S → ℚ) (w : Fin S → ℝ) (d : ℝ) : ℝ :=
  ∑ s : Fin S,
    if inEvent (src s) = false ∧ Reachable adm inEvent true ∧
        cellInfDist adm inEvent (src s) true < d
      then w s else 0

/-- **Bounded-radius anti-concentration bound (`bounded_radius_anti_concentration`):**
For any target event `E` (`inEvent : ℚ → Bool`), any admissible transport plan `π` of radius `≤ ρ`,
and any ramp width `d > 0`, the transported probability of `E` is bounded by:
  `min 1 (empMass + eventBoundaryMass adm inEvent src w d + ρ / d)`.
Atoms in the boundary band are preserved explicitly with zero smoothness assumption, and
unreachable events (`¬ Reachable adm inEvent true`) contribute `0` boundary mass. -/
theorem bounded_radius_anti_concentration {S M : ℕ} {adm : ℚ → Prop}
    {src : Fin S → ℚ} {w : Fin S → ℝ} {ρ d : ℝ}
    (inEvent : ℚ → Bool)
    (hw_sum : (∑ s : Fin S, w s) = 1)
    (hd_pos : 0 < d)
    (π : TransportPlan (M := M) adm src w ρ) :
    let ind : Bool → ℝ := fun b => if b then 1 else 0
    let empMass : ℝ := ∑ s : Fin S, if inEvent (src s) then w s else 0
    planExpectation inEvent ind π ≤
      min 1 (empMass + eventBoundaryMass adm inEvent src w d + ρ / d) := by
  classical
  intro ind empMass
  apply le_min
  · -- Trivial probability upper bound `≤ 1`.
    unfold planExpectation
    calc
      ∑ s : Fin S, ∑ m : Fin M, π.mass s m * ind (inEvent (π.dst s m))
          ≤ ∑ s : Fin S, ∑ m : Fin M, π.mass s m * 1 := by
            apply Finset.sum_le_sum; intro s _
            apply Finset.sum_le_sum; intro m _
            apply mul_le_mul_of_nonneg_left _ (π.mass_nonneg s m)
            dsimp only [ind]; split_ifs <;> norm_num
      _ = ∑ s : Fin S, w s := by
            apply Finset.sum_congr rfl; intro s _
            simp only [mul_one]; exact π.mass_marginal s
      _ = 1 := hw_sum
  · -- Apply `cell_dro_loss_upper_weak_duality` with `lam = 1 / d`.
    let lam : ℝ := 1 / d
    let u : Fin S → ℝ := fun s =>
      if inEvent (src s) = true ∨
          (Reachable adm inEvent true ∧ cellInfDist adm inEvent (src s) true < d)
        then 1 else 0
    have hlam : 0 ≤ lam := div_nonneg zero_le_one (le_of_lt hd_pos)
    have hdual : ∀ s : Fin S, ∀ c : Bool, Reachable adm inEvent c →
        ind c - lam * cellInfDist adm inEvent (src s) c ≤ u s := by
      intro s c hreach
      cases c with
      | false =>
          have hnn : 0 ≤ lam * cellInfDist adm inEvent (src s) false :=
            mul_nonneg hlam (cellInfDist_nonneg adm inEvent (src s) false)
          have hu_nn : 0 ≤ u s := by dsimp only [u]; split_ifs <;> norm_num
          simp only [ind, Bool.false_eq_true, ↓reduceIte]
          linarith
      | true =>
          dsimp only [ind, u]
          by_cases hcond : inEvent (src s) = true ∨
              (Reachable adm inEvent true ∧ cellInfDist adm inEvent (src s) true < d)
          · simp only [hcond, ↓reduceIte]
            have hnn : 0 ≤ lam * cellInfDist adm inEvent (src s) true :=
              mul_nonneg hlam (cellInfDist_nonneg adm inEvent (src s) true)
            linarith
          · simp only [hcond, ↓reduceIte]
            push Not at hcond
            have hd_ge : d ≤ cellInfDist adm inEvent (src s) true := hcond.2 hreach
            have h1 : (1 : ℝ) ≤ lam * cellInfDist adm inEvent (src s) true := by
              dsimp only [lam]
              rw [one_div, inv_mul_eq_div, one_le_div hd_pos]
              exact hd_ge
            linarith
    have hup := cell_dro_loss_upper_weak_duality inEvent ind lam hlam u hdual π
    have hu_eq : (∑ s : Fin S, w s * u s) =
        empMass + eventBoundaryMass adm inEvent src w d := by
      unfold eventBoundaryMass
      dsimp only [empMass, u]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro s _
      cases hs : inEvent (src s) with
      | true =>
          simp only [Bool.true_eq_false, false_and, ↓reduceIte, true_or, mul_one, add_zero]
      | false =>
          simp only [Bool.false_eq_true, false_or, true_and, ↓reduceIte, zero_add]
          by_cases hrb : Reachable adm inEvent true ∧ cellInfDist adm inEvent (src s) true < d
          · simp only [hrb, and_self, ↓reduceIte, mul_one]
          · simp only [hrb, ↓reduceIte, mul_zero]
    have hlam_rho : lam * ρ = ρ / d := by dsimp only [lam]; ring
    linarith

/-- **Bounded-radius local-density transport bound (`bounded_radius_density_transport_bound`):**
When the local boundary mass obeys `eventBoundaryMass adm inEvent src w d ≤ M_K * d` for all
`0 < d ≤ d₀` (valid only up to `d₀ > 0`, with `M_K > 0` and `ρ > 0`):
- if the optimal ramp width `√(ρ / M_K)` lies inside `(0, d₀]`, the transported probability is
  bounded by `min 1 (empMass + 2 * √(M_K * ρ))`;
- if `d₀ < √(ρ / M_K)`, clamping at the maximum valid radius `d₀` yields
  `min 1 (empMass + M_K * d₀ + ρ / d₀)`. -/
theorem bounded_radius_density_transport_bound {S M : ℕ} {adm : ℚ → Prop}
    {src : Fin S → ℚ} {w : Fin S → ℝ} {ρ M_K d₀ : ℝ}
    (inEvent : ℚ → Bool)
    (hw_sum : (∑ s : Fin S, w s) = 1)
    (hρ : 0 < ρ) (hMK : 0 < M_K) (hd₀ : 0 < d₀)
    (hdens : ∀ d : ℝ, 0 < d → d ≤ d₀ → eventBoundaryMass adm inEvent src w d ≤ M_K * d)
    (π : TransportPlan (M := M) adm src w ρ) :
    let ind : Bool → ℝ := fun b => if b then 1 else 0
    let empMass : ℝ := ∑ s : Fin S, if inEvent (src s) then w s else 0
    (Real.sqrt (ρ / M_K) ≤ d₀ →
      planExpectation inEvent ind π ≤ min 1 (empMass + 2 * Real.sqrt (M_K * ρ))) ∧
    (d₀ < Real.sqrt (ρ / M_K) →
      planExpectation inEvent ind π ≤ min 1 (empMass + M_K * d₀ + ρ / d₀)) := by
  intro ind empMass
  constructor
  · intro hopt_in
    let dStar : ℝ := Real.sqrt (ρ / M_K)
    have hpos_div : 0 < ρ / M_K := div_pos hρ hMK
    have hdStar_pos : 0 < dStar := Real.sqrt_pos.mpr hpos_div
    have hbase := bounded_radius_anti_concentration inEvent hw_sum hdStar_pos π
    have hdens_star := hdens dStar hdStar_pos hopt_in
    have hsq_star : dStar * dStar = ρ / M_K := Real.mul_self_sqrt (le_of_lt hpos_div)
    have h1 : M_K * dStar = Real.sqrt (M_K * ρ) := by
      have hsq : (M_K * dStar) ^ 2 = M_K * ρ := by
        have hMK_ne : M_K ≠ 0 := ne_of_gt hMK
        calc
          (M_K * dStar) ^ 2 = M_K * M_K * (dStar * dStar) := by ring
          _ = M_K * M_K * (ρ / M_K) := by rw [hsq_star]
          _ = M_K * ρ := by field_simp [hMK_ne]
      rw [← hsq, Real.sqrt_sq (mul_nonneg (le_of_lt hMK) (le_of_lt hdStar_pos))]
    have h2 : ρ / dStar = Real.sqrt (M_K * ρ) := by
      have hsq : (ρ / dStar) ^ 2 = M_K * ρ := by
        have hMK_ne : M_K ≠ 0 := ne_of_gt hMK
        have hρ_ne : ρ ≠ 0 := ne_of_gt hρ
        calc
          (ρ / dStar) ^ 2 = ρ ^ 2 / (dStar * dStar) := by ring
          _ = ρ ^ 2 / (ρ / M_K) := by rw [hsq_star]
          _ = M_K * ρ := by field_simp [hMK_ne, hρ_ne]
      rw [← hsq, Real.sqrt_sq (div_nonneg (le_of_lt hρ) (le_of_lt hdStar_pos))]
    exact le_trans hbase (min_le_min_left 1 (by linarith))
  · intro _
    have hbase := bounded_radius_anti_concentration inEvent hw_sum hd₀ π
    have hdens_d₀ := hdens d₀ hd₀ (le_refl d₀)
    exact le_trans hbase (min_le_min_left 1 (by linarith))

end SemArb.World.SettlementCells
