import SemArb.Realization.Numbers

/-!
# Awards fixed by a published scalar

A threshold is stated in native strike units. The conversion and cash
multiplier act on both affine rates. The award at equality can differ
from either one-sided limit.
-/

set_option autoImplicit false

namespace SemArb.Realization.Measured

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact SemArb.Realization.Numbers
open exact.payout.measured

structure Valid (m : Measured) : Prop where
  left : QWF m.left_slope
  low : QWF m.left_limit
  knot : QWF m.piece.start_knot
  point : QWF m.piece.at_knot
  high : QWF m.piece.right_limit
  right : QWF m.piece.slope

def limbs (m : Measured) : Nat :=
  qLimbs m.left_slope + qLimbs m.left_limit + qLimbs m.piece.start_knot +
  qLimbs m.piece.at_knot + qLimbs m.piece.right_limit + qLimbs m.piece.slope

def award (m : Measured) (x : ℚ) : ℚ :=
  let dx := x - absQ m.piece.start_knot
  if dx < 0 then absQ m.left_limit + absQ m.left_slope * dx
  else if dx = 0 then absQ m.piece.at_knot
  else absQ m.piece.right_limit + absQ m.piece.slope * dx

theorem amount_spec (m : Measured) (x : num.Q) (hm : Valid m) (hx : QWF x)
    (cap : 2 * (limbs m + qLimbs x) + 6 < Usize.max) :
    Measured.amount m x ⦃ q =>
      QWF q ∧ absQ q = award m (absQ x) ∧ qLimbs q ≤ limbs m + qLimbs x + 2 ⦄ := by
  unfold limbs at *
  unfold Measured.amount
  apply WP.spec_bind (q_sub_spec x m.piece.start_knot hx hm.knot (by omega))
  rintro dx ⟨ed, hd, sd⟩
  apply WP.spec_bind q_zero_spec
  rintro z ⟨ez, hz, sz⟩
  apply WP.spec_bind (q_compare_spec dx z hd hz (by omega))
  intro relation cmp
  unfold award
  simp only [← ed]
  cases relation with
  | Less =>
    simp only [cmpRel, ez] at cmp
    apply WP.spec_bind (q_mul_spec m.left_slope dx hm.left hd (by omega))
    rintro slope ⟨e, h, s⟩
    refine spec_mono (q_add_spec m.left_limit slope hm.low h (by omega)) ?_
    rintro q ⟨eq, wf, size⟩
    exact ⟨wf, by rw [eq, e, ite_eq_left cmp], by omega⟩
  | Equal =>
    simp only [cmpRel, ez] at cmp
    rw [q_clone_eq, spec_ok]
    exact ⟨hm.point, by simp [cmp], by omega⟩
  | Greater =>
    simp only [cmpRel, ez] at cmp
    apply WP.spec_bind (q_mul_spec m.piece.slope dx hm.right hd (by omega))
    rintro slope ⟨e, h, s⟩
    refine spec_mono (q_add_spec m.piece.right_limit slope hm.high h (by omega)) ?_
    rintro q ⟨eq, wf, size⟩
    exact ⟨wf, by rw [eq, e, ite_eq_right (not_lt.mpr cmp.le), ite_eq_right cmp.ne'], by omega⟩

structure Terms (s : Shape) : Prop where
  left : QWF s.below_slope
  low : QWF s.below
  atKnot : QWF s.at_knot
  high : QWF s.above
  right : QWF s.above_slope

def size (s : Shape) : Nat :=
  qLimbs s.below_slope + qLimbs s.below + qLimbs s.at_knot +
  qLimbs s.above + qLimbs s.above_slope

def due (s : Shape) (strike scale multiplier x : ℚ) : ℚ :=
  let dx := x * scale - strike
  multiplier * (if dx < 0 then absQ s.below + absQ s.below_slope * dx
    else if dx = 0 then absQ s.at_knot
    else absQ s.above + absQ s.above_slope * dx)

theorem bind_spec (s : Shape) (strike : num.Q) (scale multiplier : num.PosQ)
    (hs : Terms s) (hk : QWF strike) (hd : PosQWF scale) (hm : PosQWF multiplier)
    (cap : 2 * (size s + qLimbs strike + posQLimbs scale + posQLimbs multiplier) + 2 < Usize.max) :
    Shape.bind s strike scale multiplier ⦃ m =>
      Valid m ∧ ∀ x, award m x = due s (absQ strike) (absPosQ scale) (absPosQ multiplier) x ⦄ := by
  unfold size at cap
  unfold Shape.bind
  apply WP.spec_bind (posQ_to_q_spec multiplier hm)
  rintro cash ⟨ec, hc, sc⟩
  apply WP.spec_bind (posQ_to_q_spec scale hd)
  rintro ratio ⟨er, hr, sr⟩
  apply WP.spec_bind (q_mul_spec ratio cash hr hc (by omega))
  rintro rate ⟨et, ht, st⟩
  apply WP.spec_bind (q_mul_spec s.below_slope rate hs.left ht (by omega))
  rintro left ⟨el, hl, _⟩
  apply WP.spec_bind (q_mul_spec s.below cash hs.low hc (by omega))
  rintro lo ⟨eo, ho, _⟩
  apply WP.spec_bind (q_over_spec strike .Pos scale hk hd (by omega))
  rintro k ⟨ek, hw, _⟩
  apply WP.spec_bind (q_mul_spec s.at_knot cash hs.atKnot hc (by omega))
  rintro point ⟨ep, hp, _⟩
  apply WP.spec_bind (q_mul_spec s.above cash hs.high hc (by omega))
  rintro hi ⟨ei, hh, _⟩
  apply WP.spec_bind (q_mul_spec s.above_slope rate hs.right ht (by omega))
  rintro right ⟨ea, ha, _⟩
  rw [spec_ok]
  refine ⟨⟨hl, ho, hw, hp, hh, ha⟩, ?_⟩
  intro x
  have pos := absPosQ_pos scale hd
  simp only [absSignQ, one_mul] at ek
  have change : x * absPosQ scale - absQ strike = (x - absQ k) * absPosQ scale := by
    rw [ek, sub_mul, div_mul_cancel₀ _ pos.ne']
  have sign : (x - absQ k) * absPosQ scale < 0 ↔ x - absQ k < 0 := by
    constructor
    · exact fun h => lt_of_not_ge fun h' => (not_lt.mpr (mul_nonneg h' pos.le)) h
    · exact fun h => mul_neg_of_neg_of_pos h pos
  simp only [award, due, change, sign, mul_eq_zero,
     pos.ne', or_false, eo, el, ei, ea, ep, et, ec, er]
  split_ifs <;> ring

end SemArb.Realization.Measured
