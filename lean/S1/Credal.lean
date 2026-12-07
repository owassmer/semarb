import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Defs

namespace S1
open Finset
variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
variable {I B Z T O : Type*}

/-- Two adjacent bags. Shared boundary tuples of any finite type are permitted.
The zero-mass separator contributes zero, including on unreachable slices. -/
def glue (p : I → B → 𝕜) (q : B → Z → 𝕜) (m : B → 𝕜) (i : I) (b : B) (z : Z) :=
  p i b * q b z / m b

omit [IsStrictOrderedRing 𝕜] in
theorem glueLeft [Fintype Z] (p : I → B → 𝕜) (q : B → Z → 𝕜) (m : B → 𝕜)
    (right : ∀ b, ∑ z, q b z = m b)
    (zero : ∀ i b, m b = 0 → p i b = 0) (i : I) (b : B) :
    ∑ z, glue p q m i b z = p i b := by
  unfold glue
  rw [← Finset.sum_div, ← Finset.mul_sum, right]
  by_cases h : m b = 0
  · simp [h, zero i b h]
  · field_simp

omit [IsStrictOrderedRing 𝕜] in
theorem glueRight [Fintype I] (p : I → B → 𝕜) (q : B → Z → 𝕜) (m : B → 𝕜)
    (left : ∀ b, ∑ i, p i b = m b)
    (zero : ∀ b z, m b = 0 → q b z = 0) (b : B) (z : Z) :
    ∑ i, glue p q m i b z = q b z := by
  unfold glue
  rw [← Finset.sum_div, ← Finset.sum_mul, left]
  by_cases h : m b = 0
  · simp [h, zero b z h]
  · field_simp

theorem glueNonnegative (a b m : 𝕜) (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 ≤ m) :
    0 ≤ a*b/m := div_nonneg (mul_nonneg ha hb) hm

omit [IsStrictOrderedRing 𝕜] in
theorem projectCondition [Fintype I] (p : I → B → 𝕜) (h : B → Bool) (mass : 𝕜)
    (_positive : 0 < mass) (b : B) :
    (∑ i, if h b then p i b / mass else 0) =
        if h b then (∑ i, p i b) / mass else 0 := by
  cases h b <;> simp [Finset.sum_div]

/-- One dual certificate works against every feasible distribution, including
those assigning mass to previously unseen columns. Column vectors are arbitrary. -/
theorem pricingBound [Fintype T] [Fintype I]
    (w cost : T → 𝕜) (a : T → I → 𝕜) (y rhs : I → 𝕜) (L : 𝕜) (seen : T → Prop)
    (hw : ∀ t, 0 ≤ w t) (norm : ∑ t, w t = 1)
    (rows : ∀ i, ∑ t, w t * a t i = rhs i)
    (master : ∀ t, seen t → 0 ≤ cost t - ∑ i, a t i * y i)
    (pricing : ∀ t, ¬ seen t → L ≤ cost t - ∑ i, a t i * y i) :
    (∑ i, rhs i * y i) + min 0 L ≤ ∑ t, w t * cost t := by
  classical
  have pt (t : T) : min 0 L ≤ cost t - ∑ i, a t i * y i := by
    by_cases h : seen t
    · exact (min_le_left ..).trans (master t h)
    · exact (min_le_right ..).trans (pricing t h)
  have weighted := Finset.sum_le_sum (s := Finset.univ)
    (fun t _ => mul_le_mul_of_nonneg_left (pt t) (hw t))
  simp_rw [mul_sub, Finset.mul_sum] at weighted
  rw [← Finset.sum_mul, norm, one_mul, Finset.sum_sub_distrib] at weighted
  have id : (∑ t, ∑ i, w t * (a t i * y i)) = ∑ i, rhs i * y i := by
    rw [Finset.sum_comm]
    simp_rw [← mul_assoc, ← Finset.sum_mul, rows]
  rw [id] at weighted
  linarith

omit [Field 𝕜] [IsStrictOrderedRing 𝕜] in
theorem enclosurePricing (f : T → O) (possible : T → Set O) (c : O → 𝕜)
    (lower : T → 𝕜) (sound : ∀ t, f t ∈ possible t)
    (cert : ∀ t o, o ∈ possible t → lower t ≤ c o) (t : T) :
    lower t ≤ c (f t) := cert t _ (sound t)

omit [Field 𝕜] [IsStrictOrderedRing 𝕜] in
/-- Pointwise sound intervals for the larger feasible family give a strict winner
for each member of every feasible refinement, without an independence assumption. -/
theorem decisiveUnderRefinement {K K' : Set (O → 𝕜)} (sub : K' ⊆ K)
    (lo hi : O → 𝕜) (bounds : ∀ p ∈ K, ∀ o, lo o ≤ p o ∧ p o ≤ hi o)
    (winner : O) (gap : ∀ other, other ≠ winner → hi other < lo winner) :
    ∀ p ∈ K', ∀ other, other ≠ winner → p other < p winner := by
  intro p hp other h
  exact lt_of_le_of_lt (bounds p (sub hp) other).2
    (lt_of_lt_of_le (gap other h) (bounds p (sub hp) winner).1)

theorem marginalRefinement (base : Set T) (obs : I → T → Prop) (read more : Set I)
    (sub : read ⊆ more) :
    {t ∈ base | ∀ i ∈ more, obs i t} ⊆ {t ∈ base | ∀ i ∈ read, obs i t} :=
  fun _ h => ⟨h.1, fun i hi => h.2 i (sub hi)⟩

theorem deadCoordinate (f : T → I → O) (h : ∀ t i j, f t i = f t j)
    (fallback : I) (t : T) (i : I) : f t i = f t fallback := h t i fallback

/-- Turn the universal dual lower bound into a two-sided optimum certificate.
The upper endpoint must itself be achievable, and priced-out states are still
charged against the *current* dual. No floating point equality enters the proof. -/
theorem certifiedOptimum [Fintype T] [Fintype I] (cost : T → 𝕜) (a : T → I → 𝕜)
    (y rhs : I → 𝕜) (L U z : 𝕜) (seen : T → Prop)
    (dualValue : ∑ i, rhs i * y i = U)
    (master : ∀ t, seen t → 0 ≤ cost t - ∑ i, a t i * y i)
    (unseen : ∀ t, ¬seen t → L ≤ cost t - ∑ i, a t i * y i)
    (feasible : (T → 𝕜) → Prop)
    (constraints : ∀ w, feasible w → (∀ t, 0 ≤ w t) ∧ ∑ t, w t = 1 ∧
      ∀ i, ∑ t, w t * a t i = rhs i)
    (opt : IsLeast {v | ∃ w, feasible w ∧ ∑ t, w t * cost t = v} z)
    (attained : ∃ w, feasible w ∧ ∑ t, w t * cost t = U) :
    U + min 0 L ≤ z ∧ z ≤ U := by
  obtain ⟨w,hw,eq⟩ := opt.1
  obtain ⟨nn,norm,rows⟩ := constraints w hw
  have lb := pricingBound w cost a y rhs L seen nn norm rows master unseen
  exact ⟨by simpa only [dualValue,eq] using lb, opt.2 attained⟩

end S1
