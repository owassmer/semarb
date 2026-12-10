module

public import SemArb.World.PayoffCertificates
import Mathlib.Tactic

/-!
# Exact infima of discontinuous piecewise affine payoffs

Open affine segments contribute their endpoint *limits*, while a knot contributes its
actual value. The two unbounded tails contribute their boundary limits exactly when the
left slope is nonpositive and the right slope is nonnegative. An adverse tail slope
instead supplies an actual payoff below any proposed bound.

`Piece.values` is the set of cash amounts attained by a piece. `piecewise_isGLB` derives
the finite scan's exact infimum from those value sets, including discontinuous knots
and unattained limits. Every open segment must have strictly positive length. Linking
the pieces to a compiled governing payoff, and covering its entire declared domain,
remain interpreter obligations; this module does not identify a sampled set with that
domain.
-/

set_option autoImplicit false

@[expose] public section

namespace SemArb.World.PiecewisePayoff

open PayoffCertificates

/-- Actual values of an affine payoff on a specified rational domain. -/
def affineValues (intercept slope : ℚ) (domain : Set ℚ) : Set ℚ :=
  (fun x => intercept + slope * x) '' domain

/-- A strictly positive displacement with arbitrarily small affine cash effect. -/
theorem small_positive_parameter (epsilon slope : ℚ) (he : 0 < epsilon) :
    ∃ t : ℚ, 0 < t ∧ t < 1 ∧ t * |slope| < epsilon := by
  let t : ℚ := min (1 / 2) (epsilon / (2 * (|slope| + 1)))
  have hden : 0 < 2 * (|slope| + 1) := by positivity
  have ht : 0 < t := lt_min (by norm_num) (div_pos he hden)
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hsmall : t ≤ epsilon / (2 * (|slope| + 1)) := min_le_right _ _
  have hmul := (le_div_iff₀ hden).mp hsmall
  exact ⟨t, ht, ht1, by nlinarith [abs_nonneg slope]⟩

/-- A lower bound approached from within the value set is its greatest lower bound. -/
theorem isGLB_of_approachable (values : Set ℚ) (lower : ℚ)
    (hlower : ∀ p ∈ values, lower ≤ p)
    (hclose : ∀ epsilon : ℚ, 0 < epsilon → ∃ p ∈ values, p < lower + epsilon) :
    IsGLB values lower := by
  refine ⟨hlower, ?_⟩
  intro b hb
  by_contra h
  have hlt : lower < b := lt_of_not_ge h
  obtain ⟨p, hp, happrox⟩ := hclose ((b - lower) / 2) (by linarith)
  have hbound := hb hp
  linarith

/-- Values strictly between two affine endpoint limits, parameterized by a fraction. -/
def openSegmentValues (leftValue rightValue : ℚ) : Set ℚ :=
  {p | ∃ t : ℚ, 0 < t ∧ t < 1 ∧ p = leftValue + t * (rightValue - leftValue)}

theorem open_segment_lower (leftValue rightValue t : ℚ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    min leftValue rightValue ≤ leftValue + t * (rightValue - leftValue) := by
  rcases le_total leftValue rightValue with h | h
  · rw [min_eq_left h]
    nlinarith [mul_nonneg ht (sub_nonneg.mpr h)]
  · rw [min_eq_right h]
    nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr h)]

/-- Both endpoint limits can be approached from inside the open segment. -/
theorem open_segment_approachable (leftValue rightValue epsilon : ℚ) (he : 0 < epsilon) :
    ∃ p ∈ openSegmentValues leftValue rightValue, p < min leftValue rightValue + epsilon := by
  obtain ⟨t, ht, ht1, hsmall⟩ := small_positive_parameter epsilon (rightValue - leftValue) he
  rcases le_total leftValue rightValue with h | h
  · refine ⟨leftValue + t * (rightValue - leftValue), ⟨t, ht, ht1, rfl⟩, ?_⟩
    rw [min_eq_left h]
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at hsmall
    linarith
  · refine ⟨leftValue + (1 - t) * (rightValue - leftValue),
      ⟨1 - t, by linarith, by linarith, rfl⟩, ?_⟩
    rw [min_eq_right h]
    rw [abs_of_nonpos (sub_nonpos.mpr h)] at hsmall
    nlinarith

theorem open_segment_isGLB (leftValue rightValue : ℚ) :
    IsGLB (openSegmentValues leftValue rightValue) (min leftValue rightValue) := by
  apply isGLB_of_approachable
  · rintro p ⟨t, ht, ht1, rfl⟩
    exact open_segment_lower leftValue rightValue t ht.le ht1.le
  · exact open_segment_approachable leftValue rightValue

/-- Positive interval length is the exact condition for the affine parameterization used here. -/
theorem affine_segment_values (intercept slope left right : ℚ) (hlr : left < right) :
    affineValues intercept slope (Set.Ioo left right) =
      openSegmentValues (intercept + slope * left) (intercept + slope * right) := by
  ext p
  constructor
  · rintro ⟨x, ⟨hleft, hright⟩, rfl⟩
    have hwidth : 0 < right - left := sub_pos.mpr hlr
    refine ⟨(x - left) / (right - left), div_pos (sub_pos.mpr hleft) hwidth,
      (div_lt_one hwidth).mpr (by linarith), ?_⟩
    field_simp [ne_of_gt hwidth]
    ring
  · rintro ⟨t, ht, ht1, rfl⟩
    refine ⟨left + t * (right - left), ?_, ?_⟩
    · constructor <;> nlinarith [mul_pos ht (sub_pos.mpr hlr),
        mul_pos (sub_pos.mpr ht1) (sub_pos.mpr hlr)]
    · ring

/-- Exact infimum over an actual nonempty open affine interval. -/
theorem affine_segment_isGLB (intercept slope left right : ℚ) (hlr : left < right) :
    IsGLB (affineValues intercept slope (Set.Ioo left right))
      (min (intercept + slope * left) (intercept + slope * right)) := by
  rw [affine_segment_values intercept slope left right hlr]
  exact open_segment_isGLB _ _

/-- At nonzero slope the minimizing endpoint is a limit, not an attained interior value. -/
theorem affine_segment_infimum_not_attained (intercept slope left right x : ℚ)
    (hs : slope ≠ 0) (hx : x ∈ Set.Ioo left right) :
    min (intercept + slope * left) (intercept + slope * right) < intercept + slope * x := by
  by_cases hpos : 0 < slope
  · have hleft := mul_pos hpos (sub_pos.mpr hx.1)
    have hright := mul_pos hpos (sub_pos.mpr hx.2)
    rw [min_eq_left (by nlinarith)]
    nlinarith
  · have hneg : slope < 0 := lt_of_le_of_ne (not_lt.mp hpos) hs
    have hleft := mul_pos (neg_pos.mpr hneg) (sub_pos.mpr hx.1)
    have hright := mul_pos (neg_pos.mpr hneg) (sub_pos.mpr hx.2)
    rw [min_eq_right (by nlinarith)]
    nlinarith

/-- A closed nonnegative half-ray attains its floor at its starting point. -/
theorem right_half_ray_isLeast (intercept slope start : ℚ) (hs : 0 ≤ slope) :
    IsLeast (affineValues intercept slope (Set.Ici start)) (intercept + slope * start) := by
  constructor
  · exact ⟨start, by simp, rfl⟩
  · rintro p ⟨x, hx, rfl⟩
    nlinarith [mul_nonneg hs (sub_nonneg.mpr hx)]

theorem left_half_ray_isLeast (intercept slope start : ℚ) (hs : slope ≤ 0) :
    IsLeast (affineValues intercept slope (Set.Iic start)) (intercept + slope * start) := by
  constructor
  · exact ⟨start, by simp, rfl⟩
  · rintro p ⟨x, hx, rfl⟩
    nlinarith [mul_nonneg (neg_nonneg.mpr hs) (sub_nonneg.mpr hx)]

/-- An open right tail has the same infimum even if the boundary knot has another value. -/
theorem right_ray_isGLB (intercept slope start : ℚ) (hs : 0 ≤ slope) :
    IsGLB (affineValues intercept slope (Set.Ioi start)) (intercept + slope * start) := by
  apply isGLB_of_approachable
  · rintro p ⟨x, hx, rfl⟩
    nlinarith [mul_nonneg hs (sub_pos.mpr hx).le]
  · intro epsilon he
    obtain ⟨t, ht, _, hsmall⟩ := small_positive_parameter epsilon slope he
    rw [abs_of_nonneg hs] at hsmall
    refine ⟨intercept + slope * (start + t), ⟨start + t, by simp only [Set.mem_Ioi]; linarith, rfl⟩, ?_⟩
    nlinarith

theorem left_ray_isGLB (intercept slope start : ℚ) (hs : slope ≤ 0) :
    IsGLB (affineValues intercept slope (Set.Iio start)) (intercept + slope * start) := by
  apply isGLB_of_approachable
  · rintro p ⟨x, hx, rfl⟩
    nlinarith [mul_nonneg (neg_nonneg.mpr hs) (sub_pos.mpr hx).le]
  · intro epsilon he
    obtain ⟨t, ht, _, hsmall⟩ := small_positive_parameter epsilon slope he
    rw [abs_of_nonpos hs] at hsmall
    refine ⟨intercept + slope * (start - t), ⟨start - t, by simp only [Set.mem_Iio]; linarith, rfl⟩, ?_⟩
    nlinarith

/-- The right-tail slope test is necessary for any finite payoff floor. -/
theorem right_ray_unbounded (intercept slope start bound : ℚ) (hs : slope < 0) :
    ∃ p ∈ affineValues intercept slope (Set.Ioi start), p < bound := by
  obtain ⟨t, ht, hlow⟩ := negative_ray_unbounded (intercept + slope * start) slope bound hs
  refine ⟨intercept + slope * (start + t + 1),
    ⟨start + t + 1, by simp only [Set.mem_Ioi]; linarith, rfl⟩, ?_⟩
  nlinarith

/-- A positive left-tail slope loses without bound as the underlying tends to minus infinity. -/
theorem left_ray_unbounded (intercept slope start bound : ℚ) (hs : 0 < slope) :
    ∃ p ∈ affineValues intercept slope (Set.Iio start), p < bound := by
  obtain ⟨t, ht, hlow⟩ := negative_ray_unbounded (intercept + slope * start) (-slope) bound
    (neg_neg_of_pos hs)
  refine ⟨intercept + slope * (start - t - 1),
    ⟨start - t - 1, by simp only [Set.mem_Iio]; linarith, rfl⟩, ?_⟩
  nlinarith

/-! ## Complete finite scan, with actual knot values separate from limiting values -/

/-- Pieces are the mathematical pieces of one payoff, not sampled underlying prices. -/
inductive Piece where
  | knot (value : ℚ)
  | openSegment (intercept slope left right : ℚ)
  | rightRay (intercept slope start : ℚ)
  | leftRay (intercept slope start : ℚ)

def Piece.values : Piece → Set ℚ
  | .knot value => {value}
  | .openSegment intercept slope left right => affineValues intercept slope (Set.Ioo left right)
  | .rightRay intercept slope start => affineValues intercept slope (Set.Ioi start)
  | .leftRay intercept slope start => affineValues intercept slope (Set.Iio start)

/-- Every interval is nonempty and each unbounded tail has a finite floor. -/
def Piece.Admissible : Piece → Prop
  | .knot _ => True
  | .openSegment _ _ left right => left < right
  | .rightRay _ slope _ => 0 ≤ slope
  | .leftRay _ slope _ => slope ≤ 0

/-- The scalar computed by the exact piece scan. -/
def Piece.infimum : Piece → ℚ
  | .knot value => value
  | .openSegment intercept slope left right =>
      min (intercept + slope * left) (intercept + slope * right)
  | .rightRay intercept slope start => intercept + slope * start
  | .leftRay intercept slope start => intercept + slope * start

theorem Piece.infimum_isGLB (piece : Piece) (h : piece.Admissible) :
    IsGLB piece.values piece.infimum := by
  cases piece with
  | knot value =>
      constructor
      · intro p hp
        have heq : p = value := Set.mem_singleton_iff.mp hp
        exact heq.ge
      · intro b hb
        exact hb (Set.mem_singleton value)
  | openSegment intercept slope left right => exact affine_segment_isGLB _ _ _ _ h
  | rightRay intercept slope start => exact right_ray_isGLB _ _ _ h
  | leftRay intercept slope start => exact left_ray_isGLB _ _ _ h

/-- The minimum of all knot values and permitted endpoint limits is the exact infimum of
the whole piecewise payoff. No attainment assertion is introduced at a discontinuity. -/
theorem piecewise_isGLB {I : Type*} [Fintype I]
    (hne : (Finset.univ : Finset I).Nonempty) (pieces : I → Piece)
    (hadmissible : ∀ i, (pieces i).Admissible) :
    IsGLB {p : ℚ | ∃ i, p ∈ (pieces i).values}
      (Finset.univ.inf' hne (fun i => (pieces i).infimum)) := by
  exact finite_union_isGLB hne (fun i => (pieces i).values)
    (fun i => (pieces i).infimum) (fun i => (pieces i).infimum_isGLB (hadmissible i))

/-- The nonempty-interval premise cannot be omitted: a zero-length open segment has no values. -/
theorem zero_length_segment_empty (intercept slope point : ℚ) :
    affineValues intercept slope (Set.Ioo point point) = ∅ := by
  simp [affineValues]

/-- At a discontinuity the actual knot can beat both limits. -/
theorem knot_below_limits_control :
    (Piece.knot (-3)).infimum < (Piece.openSegment 1 1 0 1).infimum ∧
    (Piece.openSegment 1 1 0 1).infimum = 1 := by
  norm_num [Piece.infimum]

/-- Conversely, an unattained segment limit can beat every actual knot in the scan. -/
theorem limit_below_knots_control :
    (Piece.openSegment 1 1 0 1).infimum < min (Piece.knot 10).infimum (Piece.knot 20).infimum ∧
    (∀ x : ℚ, x ∈ Set.Ioo 0 1 → (1 : ℚ) < 1 + x) := by
  constructor
  · norm_num [Piece.infimum]
  · intro x hx
    linarith [hx.1]

end SemArb.World.PiecewisePayoff
