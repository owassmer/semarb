module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Rat.Floor
public import Mathlib.Algebra.Order.Group.Bounds
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Payoff certificates over their actual support

A fixed ticket is charged when an order begins to fill. Its fractional-fill profit is
discontinuous at zero. The certificate below is its exact *infimum*, and need not be an
attained minimum. A positive least fill changes the answer; both domains are proved here.

Separate payoff infima always give a lower bound on a jointly feasible world. Equality
requires jointly selectable near-minimizers. Product support is a sufficient condition;
different coordinate names are not. This is a statement about feasible worlds, not about
probabilistic independence.

The generator certificate checks a portfolio on a finite family of payoff generators and
recession directions. Its conclusion applies to every payoff represented by that family,
including signed inventories. Establishing that the representation covers the governing
worlds is a separate compiler obligation.
-/

set_option autoImplicit false

namespace SemArb.World.PayoffCertificates

open scoped BigOperators

/-- Profit after a fraction of an order fills; the ticket is paid exactly on positive fills. -/
def partialFillPnl (profit ticket fraction : ℚ) : ℚ :=
  fraction * profit - if 0 < fraction then ticket else 0

/-- The greatest lower bound when every rational fraction in `[0,1]` is feasible, including zero and full fill. -/
def partialFillInfimum (profit ticket : ℚ) : ℚ := min 0 profit - ticket

@[simp] theorem partialFillPnl_zero (profit ticket : ℚ) :
    partialFillPnl profit ticket 0 = 0 := by simp [partialFillPnl]

@[simp] theorem partialFillPnl_one (profit ticket : ℚ) :
    partialFillPnl profit ticket 1 = profit - ticket := by simp [partialFillPnl]

/-- The linear part of profit is bounded by its two endpoints. -/
theorem fractional_linear_lower (profit fraction : ℚ)
    (hzero : 0 ≤ fraction) (hone : fraction ≤ 1) :
    min 0 profit ≤ fraction * profit := by
  rcases le_total 0 profit with hp | hp
  · rw [min_eq_left hp]
    exact mul_nonneg hzero hp
  · rw [min_eq_right hp]
    nlinarith

theorem partialFillInfimum_nonpos (profit ticket : ℚ) (ht : 0 ≤ ticket) :
    partialFillInfimum profit ticket ≤ 0 := by
  unfold partialFillInfimum
  have := min_le_left (0 : ℚ) profit
  linarith

/-- The checker's outer zero clamp is redundant for nonnegative tickets. -/
theorem fractional_checker_formula_eq (profit ticket : ℚ) (ht : 0 ≤ ticket) :
    min 0 (min 0 profit - ticket) = partialFillInfimum profit ticket := by
  exact min_eq_right (partialFillInfimum_nonpos profit ticket ht)

/-- The formula used by the fractional-fill checker is a valid bound at every fraction. -/
theorem partialFillInfimum_le (profit ticket fraction : ℚ) (ht : 0 ≤ ticket)
    (hzero : 0 ≤ fraction) (hone : fraction ≤ 1) :
    partialFillInfimum profit ticket ≤ partialFillPnl profit ticket fraction := by
  by_cases hpos : 0 < fraction
  · simp only [partialFillPnl, ite_eq_left hpos, partialFillInfimum]
    linarith [fractional_linear_lower profit fraction hzero hone]
  · have hz : fraction = 0 := le_antisymm (not_lt.mp hpos) hzero
    subst fraction
    simpa using partialFillInfimum_nonpos profit ticket ht

/-- A rational positive fill approaches the bound as closely as requested. -/
theorem partialFillInfimum_approachable (profit ticket epsilon : ℚ)
    (he : 0 < epsilon) :
    ∃ fraction : ℚ, 0 ≤ fraction ∧ fraction ≤ 1 ∧
      partialFillPnl profit ticket fraction < partialFillInfimum profit ticket + epsilon := by
  rcases le_total profit 0 with hp | hp
  · refine ⟨1, by norm_num, le_rfl, ?_⟩
    simp only [partialFillPnl_one, partialFillInfimum, min_eq_right hp]
    linarith
  · by_cases hz : profit = 0
    · subst profit
      refine ⟨1, by norm_num, le_rfl, ?_⟩
      simpa [partialFillInfimum] using he
    · have hp' : 0 < profit := lt_of_le_of_ne hp (Ne.symm hz)
      let fraction : ℚ := min 1 (epsilon / (2 * profit))
      have hfpos : 0 < fraction := lt_min (by norm_num) (div_pos he (by linarith))
      have hfle : fraction ≤ epsilon / (2 * profit) := min_le_right _ _
      have hmul : fraction * profit ≤ epsilon / 2 := by
        have := (le_div_iff₀ (show 0 < 2 * profit by linarith)).mp hfle
        nlinarith
      refine ⟨fraction, hfpos.le, min_le_left _ _, ?_⟩
      simp only [partialFillPnl, ite_eq_left hfpos, partialFillInfimum, min_eq_left hp]
      linarith

/-- Exact greatest-lower-bound statement, which does not assert a minimizing fill exists. -/
theorem partialFillInfimum_isGLB (profit ticket : ℚ) (ht : 0 ≤ ticket) :
    IsGLB {p : ℚ | ∃ fraction : ℚ, 0 ≤ fraction ∧ fraction ≤ 1 ∧
      p = partialFillPnl profit ticket fraction} (partialFillInfimum profit ticket) := by
  constructor
  · rintro p ⟨fraction, hzero, hone, rfl⟩
    exact partialFillInfimum_le profit ticket fraction ht hzero hone
  · intro b hb
    by_contra h
    have hlt : partialFillInfimum profit ticket < b := lt_of_not_ge h
    obtain ⟨fraction, hzero, hone, hclose⟩ :=
      partialFillInfimum_approachable profit ticket
        ((b - partialFillInfimum profit ticket) / 2) (by linarith)
    have hbound := hb ⟨fraction, hzero, hone, rfl⟩
    linarith

/-- With positive complete-fill profit and ticket, no fraction attains the infimum. -/
theorem partialFillInfimum_not_attained (profit ticket fraction : ℚ)
    (hp : 0 < profit) (ht : 0 < ticket) (hzero : 0 ≤ fraction) :
    partialFillInfimum profit ticket < partialFillPnl profit ticket fraction := by
  by_cases hpos : 0 < fraction
  · simp only [partialFillInfimum, min_eq_left hp.le, partialFillPnl, ite_eq_left hpos]
    have := mul_pos hpos hp
    linarith
  · have hz : fraction = 0 := le_antisymm (not_lt.mp hpos) hzero
    subst fraction
    simp only [partialFillPnl_zero, partialFillInfimum, min_eq_left hp.le]
    linarith

/-- At nonpositive complete-fill profit, full execution attains the bound. -/
theorem partialFillInfimum_attained_at_full (profit ticket : ℚ) (hp : profit ≤ 0) :
    partialFillPnl profit ticket 1 = partialFillInfimum profit ticket := by
  simp [partialFillInfimum, min_eq_right hp]

/-- A positive least-fill fraction gives an attained, generally larger, lower bound. -/
def leastFillMinimum (profit ticket leastFraction : ℚ) : ℚ :=
  min 0 (min (leastFraction * profit) profit - ticket)

theorem leastFillMinimum_le (profit ticket leastFraction fraction : ℚ)
    (hl : 0 < leastFraction) (hf : fraction = 0 ∨ leastFraction ≤ fraction)
    (hone : fraction ≤ 1) :
    leastFillMinimum profit ticket leastFraction ≤ partialFillPnl profit ticket fraction := by
  rcases hf with rfl | hf
  · simp [leastFillMinimum]
  · have hpos : 0 < fraction := lt_of_lt_of_le hl hf
    simp only [partialFillPnl, ite_eq_left hpos]
    have hinner : min (leastFraction * profit) profit ≤ fraction * profit := by
      rcases le_total 0 profit with hp | hp
      · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hf hp)
      · exact (min_le_right _ _).trans (by nlinarith)
    exact (min_le_right _ _).trans (sub_le_sub_right hinner ticket)

/-- The minimum on `{0} ∪ [leastFraction,1]` occurs at zero, the first fill, or full fill. -/
theorem leastFillMinimum_attained (profit ticket leastFraction : ℚ)
    (hl : 0 < leastFraction) (hl1 : leastFraction ≤ 1) :
    ∃ fraction : ℚ, (fraction = 0 ∨ leastFraction ≤ fraction) ∧ fraction ≤ 1 ∧
      partialFillPnl profit ticket fraction = leastFillMinimum profit ticket leastFraction := by
  by_cases hmin : 0 ≤ min (leastFraction * profit) profit - ticket
  · refine ⟨0, Or.inl rfl, by norm_num, ?_⟩
    simp [leastFillMinimum, min_eq_left hmin]
  · have hmin' : min (leastFraction * profit) profit - ticket ≤ 0 := (not_le.mp hmin).le
    rcases le_total (leastFraction * profit) profit with hp | hp
    · refine ⟨leastFraction, Or.inr le_rfl, hl1, ?_⟩
      unfold leastFillMinimum
      rw [min_eq_right hmin', min_eq_left hp]
      simp [partialFillPnl, hl]
    · refine ⟨1, Or.inr hl1, le_rfl, ?_⟩
      unfold leastFillMinimum
      rw [min_eq_right hmin', min_eq_right hp]
      simp

/-- The same minimum is exact on an integer quantity grid of `lots` equal-size fills. -/
theorem integer_lot_lower (profit ticket : ℚ) (lots filled : ℕ)
    (hn : 0 < lots) (hk : filled ≤ lots) :
    leastFillMinimum profit ticket (1 / (lots : ℚ)) ≤
      partialFillPnl profit ticket ((filled : ℚ) / (lots : ℚ)) := by
  have hnq : (0 : ℚ) < lots := by exact_mod_cast hn
  apply leastFillMinimum_le profit ticket (1 / (lots : ℚ))
    ((filled : ℚ) / (lots : ℚ)) (div_pos (by norm_num) hnq)
  · by_cases hz : filled = 0
    · exact Or.inl (by simp [hz])
    · apply Or.inr
      apply (div_le_div_iff_of_pos_right hnq).mpr
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hz)
  · apply (div_le_one hnq).mpr
    exact_mod_cast hk

/-- Zero, one lot, or all lots attain the exact discrete minimum. -/
theorem integer_lot_minimum_attained (profit ticket : ℚ) (lots : ℕ) (hn : 0 < lots) :
    ∃ filled : ℕ, filled ≤ lots ∧
      partialFillPnl profit ticket ((filled : ℚ) / (lots : ℚ)) =
        leastFillMinimum profit ticket (1 / (lots : ℚ)) := by
  have hnq : (0 : ℚ) < lots := by exact_mod_cast hn
  have hleast : 0 < (1 : ℚ) / lots := div_pos (by norm_num) hnq
  by_cases hmin : 0 ≤ min ((1 / (lots : ℚ)) * profit) profit - ticket
  · refine ⟨0, Nat.zero_le _, ?_⟩
    unfold leastFillMinimum
    rw [min_eq_left hmin]
    simp
  · have hmin' : min ((1 / (lots : ℚ)) * profit) profit - ticket ≤ 0 :=
      (not_le.mp hmin).le
    rcases le_total ((1 / (lots : ℚ)) * profit) profit with hp | hp
    · refine ⟨1, hn, ?_⟩
      unfold leastFillMinimum
      rw [min_eq_right hmin', min_eq_left hp]
      simp only [Nat.cast_one, partialFillPnl, ite_eq_left hleast]
    · refine ⟨lots, le_rfl, ?_⟩
      unfold leastFillMinimum
      rw [min_eq_right hmin', min_eq_right hp]
      simp [ne_of_gt hnq]

/-- The integer-lot certificate supplies a minimizing execution, not just a limit. -/
theorem integer_lot_minimum_isLeast (profit ticket : ℚ) (lots : ℕ) (hn : 0 < lots) :
    IsLeast {p : ℚ | ∃ filled : ℕ, filled ≤ lots ∧
      p = partialFillPnl profit ticket ((filled : ℚ) / (lots : ℚ))}
      (leastFillMinimum profit ticket (1 / (lots : ℚ))) := by
  constructor
  · obtain ⟨filled, hk, heq⟩ := integer_lot_minimum_attained profit ticket lots hn
    exact ⟨filled, hk, heq.symm⟩
  · rintro p ⟨filled, hk, rfl⟩
    exact integer_lot_lower profit ticket lots filled hn hk

/-! ## Sums and joint support -/

/-- Each component's bound remains valid on any coupled support. -/
theorem sum_lower_bound {I W : Type*} [Fintype I]
    (feasible : W → Prop) (payoff : I → W → ℚ) (lower : I → ℚ)
    (hlower : ∀ i w, feasible w → lower i ≤ payoff i w) :
    ∀ w, feasible w → (∑ i, lower i) ≤ ∑ i, payoff i w := by
  intro w hw
  exact Finset.sum_le_sum (fun i _ => hlower i w hw)

/-- Independent choice of coordinates realizes all component near-minimizers simultaneously.
No probability law occurs in this hypothesis or proof. -/
theorem product_sum_approachable {I A : Type*} [Fintype I]
    (support : I → Set A) (payoff : I → A → ℚ) (lower : I → ℚ)
    (hglb : ∀ i, IsGLB (payoff i '' support i) (lower i))
    (epsilon : ℚ) (he : 0 < epsilon) :
    ∃ point : I → A, (∀ i, point i ∈ support i) ∧
      (∑ i, payoff i (point i)) < (∑ i, lower i) + epsilon := by
  classical
  let delta : ℚ := epsilon / ((Fintype.card I : ℚ) + 1)
  have hcard : (0 : ℚ) ≤ Fintype.card I := Nat.cast_nonneg _
  have hd : 0 < delta := div_pos he (by linarith)
  have hchoose : ∀ i, ∃ a, a ∈ support i ∧ payoff i a < lower i + delta := by
    intro i
    obtain ⟨y, ⟨a, ha, rfl⟩, _, hy⟩ := (hglb i).exists_between_self_add hd
    exact ⟨a, ha, hy⟩
  choose point hs hp using hchoose
  refine ⟨point, hs, ?_⟩
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hp i).le)
  have hconst : (∑ _i : I, delta) = (Fintype.card I : ℚ) * delta := by simp
  rw [Finset.sum_add_distrib, hconst] at hsum
  have hprod : (Fintype.card I : ℚ) * delta < epsilon := by
    have hdiv : delta * ((Fintype.card I : ℚ) + 1) = epsilon := by
      dsimp [delta]
      exact div_mul_cancel₀ epsilon (by linarith)
    nlinarith
  linarith

/-- Exact additivity of infima on product support, including nonattained component infima. -/
theorem product_sum_isGLB {I A : Type*} [Fintype I]
    (support : I → Set A) (payoff : I → A → ℚ) (lower : I → ℚ)
    (hglb : ∀ i, IsGLB (payoff i '' support i) (lower i)) :
    IsGLB {p : ℚ | ∃ point : I → A, (∀ i, point i ∈ support i) ∧
      p = ∑ i, payoff i (point i)} (∑ i, lower i) := by
  constructor
  · rintro p ⟨point, hp, rfl⟩
    exact Finset.sum_le_sum (fun i _ => (hglb i).1 ⟨point i, hp i, rfl⟩)
  · intro b hb
    by_contra h
    have hlt : (∑ i, lower i) < b := lt_of_not_ge h
    obtain ⟨point, hp, hclose⟩ := product_sum_approachable support payoff lower hglb
      ((b - ∑ i, lower i) / 2) (by linarith)
    have hbound := hb ⟨point, hp, rfl⟩
    linarith

/-- The checker's sum of per-leg formulas is the exact infimum on the fill hypercube. -/
theorem fractional_fill_sum_isGLB {I : Type*} [Fintype I]
    (profit ticket : I → ℚ) (ht : ∀ i, 0 ≤ ticket i) :
    IsGLB {p : ℚ | ∃ fraction : I → ℚ,
      (∀ i, 0 ≤ fraction i ∧ fraction i ≤ 1) ∧
      p = ∑ i, partialFillPnl (profit i) (ticket i) (fraction i)}
      (∑ i, partialFillInfimum (profit i) (ticket i)) := by
  apply product_sum_isGLB (fun _ => Set.Icc (0 : ℚ) 1)
    (fun i => partialFillPnl (profit i) (ticket i))
  intro i
  convert partialFillInfimum_isGLB (profit i) (ticket i) (ht i) using 1
  ext p
  constructor
  · rintro ⟨fraction, ⟨hzero, hone⟩, rfl⟩
    exact ⟨fraction, hzero, hone, rfl⟩
  · rintro ⟨fraction, hzero, hone, rfl⟩
    exact ⟨fraction, ⟨hzero, hone⟩, rfl⟩

/-- Any restriction of the fill hypercube retains the bound; exactness needs a separate witness. -/
theorem fractional_fill_sum_lower {I : Type*} [Fintype I]
    (profit ticket fraction : I → ℚ) (ht : ∀ i, 0 ≤ ticket i)
    (hf : ∀ i, 0 ≤ fraction i ∧ fraction i ≤ 1) :
    (∑ i, partialFillInfimum (profit i) (ticket i)) ≤
      ∑ i, partialFillPnl (profit i) (ticket i) (fraction i) := by
  exact Finset.sum_le_sum (fun i _ =>
    partialFillInfimum_le (profit i) (ticket i) (fraction i) (ht i) (hf i).1 (hf i).2)

/-- Taking a finite minimum combines exact infimum certificates over alternative supports. -/
theorem finite_union_isGLB {I : Type*} [Fintype I]
    (hne : (Finset.univ : Finset I).Nonempty)
    (values : I → Set ℚ) (lower : I → ℚ)
    (hglb : ∀ i, IsGLB (values i) (lower i)) :
    IsGLB {p : ℚ | ∃ i, p ∈ values i} (Finset.univ.inf' hne lower) := by
  constructor
  · rintro p ⟨i, hp⟩
    exact (Finset.inf'_le lower (Finset.mem_univ i)).trans ((hglb i).1 hp)
  · intro b hb
    exact Finset.le_inf' hne lower (fun i _ => (hglb i).2
      (fun p hp => hb ⟨i, hp⟩))

/-- Strict violation of an exact infimum has a genuine feasible counterexample even
when the infimum itself is not attained. -/
theorem infimum_breach_has_outcome (values : Set ℚ) (lower cap : ℚ)
    (hglb : IsGLB values lower) (hbreach : lower < -cap) :
    ∃ p ∈ values, p < -cap := by
  obtain ⟨p, hp, _, hlt⟩ := hglb.exists_between hbreach
  exact ⟨p, hp, hlt⟩

/-! ## Sequential execution: completed legs plus one partial leg -/

/-- Candidate lower bound during the next leg, including the zero-fill point. -/
def sequentialStepInfimum (completed profit ticket : ℚ) : ℚ :=
  min completed (min (completed - ticket) (completed + profit - ticket))

/-- The left-associated scan expression is the same three-way minimum. -/
theorem sequential_checker_formula_eq (completed profit ticket : ℚ) :
    min (min completed (completed - ticket)) (completed + profit - ticket) =
      sequentialStepInfimum completed profit ticket := by
  exact min_assoc _ _ _

theorem sequentialStepInfimum_eq (completed profit ticket : ℚ) (ht : 0 ≤ ticket) :
    sequentialStepInfimum completed profit ticket =
      completed + partialFillInfimum profit ticket := by
  unfold sequentialStepInfimum partialFillInfimum
  rcases le_total 0 profit with hp | hp
  · rw [min_eq_left hp]
    rw [min_eq_left (by linarith : completed - ticket ≤ completed + profit - ticket)]
    rw [min_eq_right (by linarith : completed - ticket ≤ completed)]
    ring
  · rw [min_eq_right hp]
    rw [min_eq_right (by linarith : completed + profit - ticket ≤ completed - ticket)]
    rw [min_eq_right (by linarith : completed + profit - ticket ≤ completed)]
    ring

theorem sequentialStepInfimum_le (completed profit ticket fraction : ℚ)
    (ht : 0 ≤ ticket) (hzero : 0 ≤ fraction) (hone : fraction ≤ 1) :
    sequentialStepInfimum completed profit ticket ≤
      completed + partialFillPnl profit ticket fraction := by
  rw [sequentialStepInfimum_eq completed profit ticket ht]
  linarith [partialFillInfimum_le profit ticket fraction ht hzero hone]

/-- The per-prefix step formula is also exact as an infimum. -/
theorem sequentialStepInfimum_isGLB (completed profit ticket : ℚ) (ht : 0 ≤ ticket) :
    IsGLB {p : ℚ | ∃ fraction : ℚ, 0 ≤ fraction ∧ fraction ≤ 1 ∧
      p = completed + partialFillPnl profit ticket fraction}
      (sequentialStepInfimum completed profit ticket) := by
  constructor
  · rintro p ⟨fraction, hzero, hone, rfl⟩
    exact sequentialStepInfimum_le completed profit ticket fraction ht hzero hone
  · intro b hb
    rw [sequentialStepInfimum_eq completed profit ticket ht]
    have h := (partialFillInfimum_isGLB profit ticket ht).2
      (show b - completed ∈ lowerBounds {p : ℚ | ∃ fraction : ℚ,
        0 ≤ fraction ∧ fraction ≤ 1 ∧ p = partialFillPnl profit ticket fraction} from by
        rintro p ⟨fraction, hzero, hone, rfl⟩
        have hbound := hb ⟨fraction, hzero, hone, rfl⟩
        linarith)
    linarith

/-- Net profit of all legs completed before the active leg in a fixed execution sequence. -/
def sequenceCompleted {n : ℕ} (profit ticket : Fin n → ℚ) (active : Fin n) : ℚ :=
  ∑ i ∈ Finset.univ.filter (fun i => i < active), (profit i - ticket i)

/-- The finite scan of sequential step bounds is the exact infimum over sequential prefixes. -/
theorem sequential_fill_isGLB {n : ℕ} (hn : 0 < n)
    (profit ticket : Fin n → ℚ) (ht : ∀ i, 0 ≤ ticket i) :
    IsGLB {p : ℚ | ∃ active : Fin n, ∃ fraction : ℚ,
      0 ≤ fraction ∧ fraction ≤ 1 ∧
      p = sequenceCompleted profit ticket active +
        partialFillPnl (profit active) (ticket active) fraction}
      (Finset.univ.inf' (show (Finset.univ : Finset (Fin n)).Nonempty from
        ⟨⟨0, hn⟩, Finset.mem_univ _⟩)
        (fun active => sequentialStepInfimum (sequenceCompleted profit ticket active)
          (profit active) (ticket active))) := by
  refine finite_union_isGLB ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    (fun active => {p : ℚ | ∃ fraction : ℚ, 0 ≤ fraction ∧ fraction ≤ 1 ∧
      p = sequenceCompleted profit ticket active +
        partialFillPnl (profit active) (ticket active) fraction})
    (fun active => sequentialStepInfimum (sequenceCompleted profit ticket active)
      (profit active) (ticket active)) ?_
  intro active
  exact sequentialStepInfimum_isGLB (sequenceCompleted profit ticket active)
    (profit active) (ticket active) (ht active)

/-! ## Polyhedral payoff support -/

/-- A portfolio's cash payoff; inventory coefficients may have either sign. -/
def portfolioPayoff {I : Type*} [Fintype I] (inventory payout : I → ℚ) : ℚ :=
  ∑ i, inventory i * payout i

/-- Payoffs represented by convex combinations of vertices and nonnegative recession rays. -/
def generatedPayoff {I V R : Type*} [Fintype V] [Fintype R]
    (vertex : V → I → ℚ) (ray : R → I → ℚ)
    (weight : V → ℚ) (scale : R → ℚ) : I → ℚ :=
  fun i => (∑ v, weight v * vertex v i) + ∑ r, scale r * ray r i

theorem portfolioPayoff_generated {I V R : Type*}
    [Fintype I] [Fintype V] [Fintype R]
    (inventory : I → ℚ) (vertex : V → I → ℚ) (ray : R → I → ℚ)
    (weight : V → ℚ) (scale : R → ℚ) :
    portfolioPayoff inventory (generatedPayoff vertex ray weight scale) =
      (∑ v, weight v * portfolioPayoff inventory (vertex v)) +
      ∑ r, scale r * portfolioPayoff inventory (ray r) := by
  unfold portfolioPayoff generatedPayoff
  simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  congr 1 <;> rw [Finset.sum_comm] <;>
    apply Finset.sum_congr rfl <;> intro j _ <;>
    apply Finset.sum_congr rfl <;> intro i _ <;> ring

/-- Vertex and ray checks imply a lower bound over the whole generated payoff set. -/
theorem generatedPayoff_lower_bound {I V R : Type*}
    [Fintype I] [Fintype V] [Fintype R]
    (inventory : I → ℚ) (vertex : V → I → ℚ) (ray : R → I → ℚ)
    (weight : V → ℚ) (scale : R → ℚ) (lower : ℚ)
    (hw : ∀ v, 0 ≤ weight v) (hws : ∑ v, weight v = 1)
    (hs : ∀ r, 0 ≤ scale r)
    (hv : ∀ v, lower ≤ portfolioPayoff inventory (vertex v))
    (hr : ∀ r, 0 ≤ portfolioPayoff inventory (ray r)) :
    lower ≤ portfolioPayoff inventory (generatedPayoff vertex ray weight scale) := by
  rw [portfolioPayoff_generated]
  have hver := Finset.sum_le_sum (s := Finset.univ)
    (fun v _ => mul_le_mul_of_nonneg_left (hv v) (hw v))
  have hbase : (∑ v, weight v * lower) = lower := by
    rw [← Finset.sum_mul, hws, one_mul]
  rw [hbase] at hver
  have hray : 0 ≤ ∑ r, scale r * portfolioPayoff inventory (ray r) :=
    Finset.sum_nonneg (fun r _ => mul_nonneg (hs r) (hr r))
  linarith

/-- A finite certificate reaches every governing world only through a support-coverage proof. -/
theorem world_payoff_lower_bound {I V R W : Type*}
    [Fintype I] [Fintype V] [Fintype R]
    (inventory : I → ℚ) (vertex : V → I → ℚ) (ray : R → I → ℚ)
    (world : W → I → ℚ) (feasible : W → Prop) (lower : ℚ)
    (hcover : ∀ w, feasible w → ∃ (weight : V → ℚ) (scale : R → ℚ),
      (∀ v, 0 ≤ weight v) ∧ (∑ v, weight v = 1) ∧ (∀ r, 0 ≤ scale r) ∧
      world w = generatedPayoff vertex ray weight scale)
    (hv : ∀ v, lower ≤ portfolioPayoff inventory (vertex v))
    (hr : ∀ r, 0 ≤ portfolioPayoff inventory (ray r)) :
    ∀ w, feasible w → lower ≤ portfolioPayoff inventory (world w) := by
  intro w hw
  obtain ⟨weight, scale, hwgt, hsum, hscale, hworld⟩ := hcover w hw
  rw [hworld]
  exact generatedPayoff_lower_bound inventory vertex ray weight scale lower
    hwgt hsum hscale hv hr

/-- A negative recession slope yields arbitrarily negative portfolio cash payoff. -/
theorem negative_ray_unbounded (intercept slope bound : ℚ) (hs : slope < 0) :
    ∃ scale : ℚ, 0 ≤ scale ∧ intercept + scale * slope < bound := by
  let scale : ℚ := max 0 ((intercept - bound + 1) / (-slope))
  have hscale : (intercept - bound + 1) / (-slope) ≤ scale := le_max_right _ _
  have hmul := (div_le_iff₀ (show 0 < -slope by linarith)).mp hscale
  refine ⟨scale, le_max_left _ _, ?_⟩
  nlinarith

/-- On the whole rational line, an affine payoff has a finite floor exactly at zero slope. -/
theorem full_line_affine_bounded_iff (intercept slope : ℚ) :
    (∃ lower : ℚ, ∀ x : ℚ, lower ≤ intercept + slope * x) ↔ slope = 0 := by
  constructor
  · rintro ⟨lower, hlower⟩
    by_contra hs
    have h := hlower ((lower - intercept - 1) / slope)
    have heq : intercept + slope * ((lower - intercept - 1) / slope) = lower - 1 := by
      field_simp [hs]
      ring
    rw [heq] at h
    linarith
  · intro hs
    subst slope
    exact ⟨intercept, by simp⟩

/-! ## Exact controls for the distinctions used by the certificates -/

/-- A profitable complete fill can still lose almost the whole ticket on a tiny fill. -/
theorem ticket_infimum_control :
    partialFillPnl 1 (1 / 10) 1 = 9 / 10 ∧
    partialFillInfimum 1 (1 / 10) = -(1 / 10) ∧
    partialFillPnl 1 (1 / 10) (1 / 100) = -(9 / 100) := by
  norm_num [partialFillPnl, partialFillInfimum]

/-- The two endpoint fills miss a negative tiny-fill outcome when there is a ticket. -/
theorem ticket_invalidates_corner_minimum :
    partialFillPnl 1 (1 / 10) (1 / 100) <
      min (partialFillPnl 1 (1 / 10) 0) (partialFillPnl 1 (1 / 10) 1) := by
  norm_num [partialFillPnl]

/-- A genuine least fill of one fifth removes the negative tiny-fill outcome in this order. -/
theorem least_fill_changes_minimum_control :
    leastFillMinimum 1 (1 / 10) (1 / 5) = 0 ∧
    partialFillInfimum 1 (1 / 10) < 0 := by
  norm_num [leastFillMinimum, partialFillInfimum]

/-- A coupled support with distinct, individually nonnegative coordinates. -/
def coupledSupport : Set (ℚ × ℚ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 = 1}

/-- Separate coordinate infima are zero, while the joint infimum is one. -/
theorem coupled_support_nonadditivity :
    IsGLB ((fun p : ℚ × ℚ => p.1) '' coupledSupport) 0 ∧
    IsGLB ((fun p : ℚ × ℚ => p.2) '' coupledSupport) 0 ∧
    IsGLB ((fun p : ℚ × ℚ => p.1 + p.2) '' coupledSupport) 1 ∧
    (0 : ℚ) + 0 < 1 := by
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · constructor
    · rintro p ⟨xy, hxy, rfl⟩
      exact hxy.1
    · intro b hb
      exact hb ⟨(0, 1), by norm_num [coupledSupport], rfl⟩
  · constructor
    · rintro p ⟨xy, hxy, rfl⟩
      exact hxy.2.1
    · intro b hb
      exact hb ⟨(1, 0), by norm_num [coupledSupport], rfl⟩
  · constructor
    · rintro p ⟨xy, hxy, rfl⟩
      exact hxy.2.2.ge
    · intro b hb
      exact hb ⟨(0, 1), by norm_num [coupledSupport], by norm_num⟩

end SemArb.World.PayoffCertificates
