import SemArb.Realization.NumbersMag
import Mathlib.Data.Rat.Floor

/-!
# Realization.NumbersQ: Full `Sign`, `PosQ`, and `Q` rational arithmetic refinement proofs

Machine-checked refinements for EVERY operation of `exact::num::{Sign, PosQ, Q}` and `int_over` /
`Int::to_q` in the fallback-free Charon + Aeneas `--release` model (`Exact.Types`, `Exact.Funs`):

- `Sign::{flip, times, clone}`
- `PosQ::{of, whole, one, unit_fraction, numer, denom, reciprocal, times, compare, to_q, clone}`
- `Int.to_q`, `int_over`
- `Q::{clone, zero, one, from_u64, from_ratio, from_u64_ratio, is_zero, is_positive, is_negative,
  neg, abs, compare, min, max, scaled, over, mul, add, sub, floored}`

Zero `sorryAx`, zero fallbacks, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

set_option autoImplicit false

namespace SemArb
namespace Realization
namespace Numbers

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact

/-! ## 1. Abstraction maps and invariants for `Q` and `Part` -/

/-- Mathematical rational value of `exact::num::Q`. -/
def absQ : num.Q → ℚ
  | .Zero => 0
  | .Of sign size => absSignQ sign * absPosQ size

/-- Canonical well-formedness of `exact::num::Q`: every nonzero rational carries a canonical
lowest-terms positive rational `PosQWF`. Zero has no sign (`Q.Zero`). -/
def QWF : num.Q → Prop
  | .Zero => True
  | .Of _ size => PosQWF size

/-- Maximum limb count of numerator and denominator of `exact::num::Q` (`0` for `Zero`). -/
def qLimbs : num.Q → Nat
  | .Zero => 0
  | .Of _ size => posQLimbs size

/-- Exact characterization of `exact::num::Part` relative to fractional part `frac ∈ [0, 1)`. -/
def PartSpec (part : num.Part) (frac : ℚ) : Prop :=
  match part with
  | .Whole => frac = 0
  | .UnderHalf => 0 < frac ∧ frac < 1 / 2
  | .Half => frac = 1 / 2
  | .OverHalf => 1 / 2 < frac ∧ frac < 1

theorem absPosQ_pos (p : num.PosQ) (hwf : PosQWF p) : 0 < absPosQ p := by
  unfold absPosQ
  exact div_pos (by exact_mod_cast hwf.1.2) (by exact_mod_cast hwf.2.1.2)

theorem absPosQ_ne_zero (p : num.PosQ) (hwf : PosQWF p) : absPosQ p ≠ 0 :=
  ne_of_gt (absPosQ_pos p hwf)

theorem posQLimbs_pos (p : num.PosQ) (hwf : PosQWF p) : 1 ≤ posQLimbs p := by
  have h1 : 1 ≤ limbCount p.numer.mag := by
    cases h : p.numer.mag with
    | Small v =>
      have hpos : 0 < v.val := by simpa [absPosMag, h, absMag] using hwf.1.2
      simp [limbCount, Nat.ne_of_gt hpos]
    | Wide l =>
      have hwf_m : MagWF p.numer.mag := hwf.1.1
      rw [h] at hwf_m
      have hlen : 2 ≤ l.words.val.length := hwf_m.1
      simp [limbCount]; omega
  unfold posQLimbs; omega

theorem absSignZ_cast_rat (s : num.Sign) : (absSignZ s : ℚ) = absSignQ s := by
  cases s <;> simp [absSignZ, absSignQ]

/-! ## 2. `Sign` and `PosQ` refinements -/

theorem sign_flip_spec (s : num.Sign) :
    num.Sign.flip s ⦃ s' => absSignQ s' = -absSignQ s ⦄ := by
  cases s <;> simp [num.Sign.flip, absSignQ]

theorem sign_times_spec (s₁ s₂ : num.Sign) :
    num.Sign.times s₁ s₂ ⦃ s' => absSignQ s' = absSignQ s₁ * absSignQ s₂ ⦄ := by
  cases s₁ <;> cases s₂ <;> simp [num.Sign.times, absSignQ]

theorem posQ_clone_eq (p : num.PosQ) :
    num.PosQ.Insts.CoreCloneClone.clone p = ok p := by
  unfold num.PosQ.Insts.CoreCloneClone.clone
  rw [posMag_clone_eq p.numer, posMag_clone_eq p.denom]
  simp

theorem posQ_numer_spec (p : num.PosQ) :
    num.PosQ.impl.numer p ⦃ n => n = p.numer ⦄ := by
  simp [num.PosQ.impl.numer]

theorem posQ_denom_spec (p : num.PosQ) :
    num.PosQ.impl.denom p ⦃ d => d = p.denom ⦄ := by
  simp [num.PosQ.impl.denom]

theorem posQ_whole_spec (numer : num.PosMag) (hwf : PosMagWF numer) :
    num.PosQ.whole numer ⦃ pq =>
      PosQWF pq ∧ absPosQ pq = (absPosMag numer : ℚ) ∧
      posQLimbs pq ≤ max (limbCount numer.mag) 1 ⦄ := by
  unfold num.PosQ.whole
  apply WP.spec_bind posMag_one_spec
  intro pm1 ⟨hpm1v, hpm1wf, hpm1lc⟩
  rw [spec_ok]
  refine ⟨⟨hwf, hpm1wf, by rw [hpm1v]; exact Nat.coprime_one_right _⟩, ?_, ?_⟩
  · simp [absPosQ, hpm1v]
  · simp [posQLimbs, hpm1lc]

theorem posQ_one_spec :
    num.PosQ.one ⦃ pq => PosQWF pq ∧ absPosQ pq = 1 ∧ posQLimbs pq = 1 ⦄ := by
  unfold num.PosQ.one
  apply WP.spec_bind posMag_one_spec
  intro pm1 ⟨hpm1v, hpm1wf, hpm1lc⟩
  refine spec_mono (posQ_whole_spec pm1 hpm1wf) ?_
  rintro pq ⟨hpqwf, hpqv, hpqlc⟩
  have hge := posQLimbs_pos pq hpqwf
  exact ⟨hpqwf, by simp [hpqv, hpm1v], by omega⟩

theorem posQ_unit_fraction_spec (denom : num.PosMag) (hwf : PosMagWF denom) :
    num.PosQ.unit_fraction denom ⦃ pq =>
      PosQWF pq ∧ absPosQ pq = 1 / (absPosMag denom : ℚ) ∧
      posQLimbs pq ≤ max (limbCount denom.mag) 1 ⦄ := by
  unfold num.PosQ.unit_fraction
  apply WP.spec_bind posMag_one_spec
  intro pm1 ⟨hpm1v, hpm1wf, hpm1lc⟩
  rw [spec_ok]
  refine ⟨⟨hpm1wf, hwf, by rw [hpm1v]; exact Nat.coprime_one_left _⟩, ?_, ?_⟩
  · simp [absPosQ, hpm1v]
  · simp [posQLimbs, hpm1lc]; omega

theorem posQ_reciprocal_spec (p : num.PosQ) (hwf : PosQWF p) :
    num.PosQ.reciprocal p ⦃ r =>
      PosQWF r ∧ absPosQ r = (absPosQ p)⁻¹ ∧ posQLimbs r = posQLimbs p ⦄ := by
  unfold num.PosQ.reciprocal
  rw [posMag_clone_eq p.denom, posMag_clone_eq p.numer]
  simp only [ok_bind, spec_ok]
  refine ⟨⟨hwf.2.1, hwf.1, hwf.2.2.symm⟩, ?_, ?_⟩
  · simp [absPosQ, inv_div]
  · simp [posQLimbs, Nat.max_comm]

theorem posQ_times_spec (a b : num.PosQ) (hwfa : PosQWF a) (hwfb : PosQWF b)
    (hcap : 2 * (posQLimbs a + posQLimbs b) + 2 < Usize.max) :
    num.PosQ.times a b ⦃ r =>
      PosQWF r ∧ absPosQ r = absPosQ a * absPosQ b ∧
      posQLimbs r ≤ posQLimbs a + posQLimbs b ⦄ := by
  unfold num.PosQ.times
  apply WP.spec_bind (posMag_mul_spec a.numer b.numer hwfa.1 hwfb.1 (by simp only [posQLimbs] at hcap; omega))
  intro num ⟨hnumv, hnumwf, hnumlc⟩
  apply WP.spec_bind (posMag_mul_spec a.denom b.denom hwfa.2.1 hwfb.2.1 (by simp only [posQLimbs] at hcap; omega))
  intro den ⟨hdenv, hdenwf, hdenlc⟩
  have hmax : max (limbCount num.mag) (limbCount den.mag) ≤ posQLimbs a + posQLimbs b := by
    simp only [posQLimbs] at *; omega
  refine spec_mono (posQ_of_spec num den hnumwf hdenwf (by omega)) ?_
  rintro pq ⟨hpqwf, hpqv, hln, hld⟩
  refine ⟨hpqwf, ?_, by simp only [posQLimbs]; omega⟩
  rw [hpqv, hnumv, hdenv, absPosQ, absPosQ]
  push_cast
  ring

theorem posQ_compare_spec (a b : num.PosQ) (hwfa : PosQWF a) (hwfb : PosQWF b)
    (hcap : posQLimbs a + posQLimbs b < Usize.max) :
    num.PosQ.compare a b ⦃ c => cmpRel c (absPosQ a) (absPosQ b) ⦄ := by
  have hda_pos : (0 : ℚ) < (absPosMag a.denom : ℚ) := by exact_mod_cast hwfa.2.1.2
  have hdb_pos : (0 : ℚ) < (absPosMag b.denom : ℚ) := by exact_mod_cast hwfb.2.1.2
  unfold num.PosQ.compare
  apply WP.spec_bind (posMag_mul_spec a.numer b.denom hwfa.1 hwfb.2.1 (by simp only [posQLimbs] at hcap; omega))
  intro lhs ⟨hlhs_v, hlhs_wf, _⟩
  apply WP.spec_bind (posMag_mul_spec b.numer a.denom hwfb.1 hwfa.2.1 (by simp only [posQLimbs] at hcap; omega))
  intro rhs ⟨hrhs_v, hrhs_wf, _⟩
  refine spec_mono (posMag_compare_spec lhs rhs hlhs_wf hrhs_wf) ?_
  intro c hc
  unfold absPosQ
  cases c with
  | Less =>
    simp only [cmpRel, hlhs_v, hrhs_v] at hc ⊢
    rw [div_lt_div_iff₀ hda_pos hdb_pos]
    exact_mod_cast hc
  | Equal =>
    simp only [cmpRel, hlhs_v, hrhs_v] at hc ⊢
    rw [div_eq_div_iff (ne_of_gt hda_pos) (ne_of_gt hdb_pos)]
    exact_mod_cast hc
  | Greater =>
    simp only [cmpRel, hlhs_v, hrhs_v] at hc ⊢
    rw [div_lt_div_iff₀ hdb_pos hda_pos]
    exact_mod_cast hc

theorem posQ_to_q_spec (p : num.PosQ) (hwf : PosQWF p) :
    num.PosQ.to_q p ⦃ q => absQ q = absPosQ p ∧ QWF q ∧ qLimbs q = posQLimbs p ⦄ := by
  unfold num.PosQ.to_q
  rw [posQ_clone_eq p]
  simp only [ok_bind, spec_ok]
  exact ⟨by simp [absQ, absSignQ], hwf, rfl⟩

/-! ## 3. `Int.to_q`, `int_over`, and `Q` constructors/predicates -/

theorem int_to_q_spec (z : num.Int) (hwf : IntWF z) :
    num.Int.to_q z ⦃ q =>
      absQ q = (absInt z : ℚ) ∧ QWF q ∧ qLimbs q ≤ max (intLimbs z) 1 ⦄ := by
  unfold num.Int.to_q
  cases z with
  | Zero => simp [absQ, absInt, QWF, qLimbs]
  | Of sign pm =>
    dsimp only
    rw [posMag_clone_eq pm]
    simp only [ok_bind]
    apply WP.spec_bind (posQ_whole_spec pm hwf)
    intro pq ⟨hpqwf, hpqv, hpqlc⟩
    rw [spec_ok]
    refine ⟨?_, hpqwf, by simp only [qLimbs, intLimbs]; exact hpqlc⟩
    cases sign <;> simp [absQ, absSignQ, absInt, hpqv]

theorem int_over_spec (numer : num.Int) (denom : num.PosMag)
    (hwfn : IntWF numer) (hwfd : PosMagWF denom)
    (hcap : 2 * max (intLimbs numer) (limbCount denom.mag) + 2 < Usize.max) :
    num.int_over numer denom ⦃ q =>
      absQ q = (absInt numer : ℚ) / (absPosMag denom : ℚ) ∧ QWF q ∧
      qLimbs q ≤ max (intLimbs numer) (limbCount denom.mag) ⦄ := by
  unfold num.int_over
  cases numer with
  | Zero =>
    simp [absQ, absInt, QWF, qLimbs]
  | Of sign pm =>
    apply WP.spec_bind (posQ_of_spec pm denom hwfn hwfd (by simpa [intLimbs] using hcap))
    intro pq ⟨hpqwf, hpqv, hln, hld⟩
    rw [spec_ok]
    refine ⟨?_, hpqwf, by simp only [qLimbs, posQLimbs, intLimbs]; omega⟩
    cases sign <;> simp [absQ, absSignQ, absInt, hpqv, neg_div]

theorem q_clone_eq (q : num.Q) :
    num.Q.Insts.CoreCloneClone.clone q = ok q := by
  cases q with
  | Zero => rfl
  | Of s pq =>
    unfold num.Q.Insts.CoreCloneClone.clone
    dsimp only
    rw [sign_clone_eq s, posQ_clone_eq pq]
    simp

theorem q_zero_spec :
    num.Q.zero ⦃ q => absQ q = 0 ∧ QWF q ∧ qLimbs q = 0 ⦄ := by
  simp [num.Q.zero, absQ, QWF, qLimbs]

theorem q_one_spec :
    num.Q.one ⦃ q => absQ q = 1 ∧ QWF q ∧ qLimbs q = 1 ⦄ := by
  unfold num.Q.one
  apply WP.spec_bind posQ_one_spec
  intro pq ⟨hpqwf, hpqv, hpqlc⟩
  rw [spec_ok]
  exact ⟨by simp [absQ, absSignQ, hpqv], hpqwf, hpqlc⟩

theorem q_from_u64_spec (v : Std.U64) :
    num.Q.from_u64 v ⦃ q => absQ q = (v.val : ℚ) ∧ QWF q ∧ qLimbs q ≤ 1 ⦄ := by
  unfold num.Q.from_u64
  apply WP.spec_bind (mag_from_u64_spec v)
  intro m ⟨hmv, hmwf, hmlc⟩
  apply WP.spec_bind (int_of_spec .Pos m hmwf)
  intro z ⟨hzv, hzwf, hzlc⟩
  refine spec_mono (int_to_q_spec z hzwf) ?_
  rintro q ⟨hqv, hqwf, hqlc⟩
  exact ⟨by simp [hqv, hzv, absSignZ, hmv], hqwf, by omega⟩

theorem q_from_ratio_spec (sign : num.Sign) (numer : num.Mag) (denom : num.PosMag)
    (hwfn : MagWF numer) (hwfd : PosMagWF denom)
    (hcap : 2 * max (limbCount numer) (limbCount denom.mag) + 2 < Usize.max) :
    num.Q.from_ratio sign numer denom ⦃ q =>
      absQ q = absSignQ sign * ((absMag numer : ℚ) / (absPosMag denom : ℚ)) ∧
      QWF q ∧ qLimbs q ≤ max (limbCount numer) (limbCount denom.mag) ⦄ := by
  unfold num.Q.from_ratio
  apply WP.spec_bind (int_of_spec sign numer hwfn)
  intro z ⟨hzv, hzwf, hzlc⟩
  refine spec_mono (int_over_spec z denom hzwf hwfd (by omega)) ?_
  rintro q ⟨hqv, hqwf, hqlc⟩
  refine ⟨?_, hqwf, by omega⟩
  rw [hqv, hzv]
  push_cast
  rw [absSignZ_cast_rat, mul_div_assoc]

theorem q_from_u64_ratio_spec (sign : num.Sign) (numer : Std.U64) (denom : num.PosMag)
    (hwfd : PosMagWF denom)
    (hcap : 2 * max 1 (limbCount denom.mag) + 2 < Usize.max) :
    num.Q.from_u64_ratio sign numer denom ⦃ q =>
      absQ q = absSignQ sign * ((numer.val : ℚ) / (absPosMag denom : ℚ)) ∧
      QWF q ∧ qLimbs q ≤ max 1 (limbCount denom.mag) ⦄ := by
  unfold num.Q.from_u64_ratio
  apply WP.spec_bind (mag_from_u64_spec numer)
  intro m ⟨hmv, hmwf, hmlc⟩
  refine spec_mono (q_from_ratio_spec sign m denom hmwf hwfd (by omega)) ?_
  rintro q ⟨hqv, hqwf, hqlc⟩
  exact ⟨by simpa [hmv] using hqv, hqwf, by omega⟩

theorem q_is_zero_spec (q : num.Q) (hwf : QWF q) :
    num.Q.is_zero q ⦃ b => b = true ↔ absQ q = 0 ⦄ := by
  cases q with
  | Zero => simp [num.Q.is_zero, absQ]
  | Of sign pq =>
    have hpos : 0 < absPosQ pq := absPosQ_pos pq hwf
    simp only [num.Q.is_zero, spec_ok, absQ]
    constructor
    · intro h; cases h
    · intro h0
      cases sign <;> simp [absSignQ] at h0 <;> linarith

theorem q_is_positive_spec (q : num.Q) (hwf : QWF q) :
    num.Q.is_positive q ⦃ b => b = true ↔ 0 < absQ q ⦄ := by
  cases q with
  | Zero => simp [num.Q.is_positive, absQ]
  | Of sign pq =>
    have hpos : 0 < absPosQ pq := absPosQ_pos pq hwf
    cases sign <;> simp [num.Q.is_positive, absQ, absSignQ] <;> linarith

theorem q_is_negative_spec (q : num.Q) (hwf : QWF q) :
    num.Q.is_negative q ⦃ b => b = true ↔ absQ q < 0 ⦄ := by
  cases q with
  | Zero => simp [num.Q.is_negative, absQ]
  | Of sign pq =>
    have hpos : 0 < absPosQ pq := absPosQ_pos pq hwf
    cases sign <;> simp [num.Q.is_negative, absQ, absSignQ] <;> linarith

theorem q_neg_spec (q : num.Q) (hwf : QWF q) :
    num.Q.neg q ⦃ r => absQ r = -absQ q ∧ QWF r ∧ qLimbs r = qLimbs q ⦄ := by
  cases q with
  | Zero => simp [num.Q.neg, absQ, QWF, qLimbs]
  | Of sign pq =>
    unfold num.Q.neg
    apply WP.spec_bind (sign_flip_spec sign)
    intro s' hs'
    rw [posQ_clone_eq pq]
    simp only [ok_bind, spec_ok]
    exact ⟨by simp [absQ, hs'], hwf, rfl⟩

theorem q_abs_spec (q : num.Q) (hwf : QWF q) :
    num.Q.abs q ⦃ r => absQ r = |absQ q| ∧ QWF r ∧ qLimbs r = qLimbs q ⦄ := by
  cases q with
  | Zero => simp [num.Q.abs, absQ, QWF, qLimbs]
  | Of sign pq =>
    have hpos : 0 < absPosQ pq := absPosQ_pos pq hwf
    unfold num.Q.abs
    dsimp only
    rw [posQ_clone_eq pq]
    simp only [ok_bind, spec_ok]
    refine ⟨?_, hwf, rfl⟩
    cases sign <;> simp [absQ, absSignQ, abs_of_pos hpos]

/-! ## 4. `Q` comparison, `min`, `max`, `scaled`, `over`, `mul`, `add`, `sub`, and `floored` -/

theorem q_compare_spec (a b : num.Q) (hwfa : QWF a) (hwfb : QWF b)
    (hcap : qLimbs a + qLimbs b < Usize.max) :
    num.Q.compare a b ⦃ c => cmpRel c (absQ a) (absQ b) ⦄ := by
  unfold num.Q.compare
  cases a with
  | Zero =>
    cases b with
    | Zero => simp [cmpRel, absQ]
    | Of sb pb =>
      have hpos : 0 < absPosQ pb := absPosQ_pos pb hwfb
      cases sb <;> simp [cmpRel, absQ, absSignQ] <;> linarith
  | Of sa pa =>
    have hposa : 0 < absPosQ pa := absPosQ_pos pa hwfa
    cases b with
    | Zero =>
      cases sa <;> simp [cmpRel, absQ, absSignQ] <;> linarith
    | Of sb pb =>
      have hposb : 0 < absPosQ pb := absPosQ_pos pb hwfb
      cases sa with
      | Pos =>
        cases sb with
        | Pos =>
          refine spec_mono (posQ_compare_spec pa pb hwfa hwfb (by simpa [qLimbs] using hcap)) ?_
          intro c hc
          cases c <;> simp only [cmpRel, absQ, absSignQ, one_mul] at hc ⊢ <;> linarith
        | Neg =>
          simp only [spec_ok, cmpRel, absQ, absSignQ]; linarith
      | Neg =>
        cases sb with
        | Pos =>
          simp only [spec_ok, cmpRel, absQ, absSignQ]; linarith
        | Neg =>
          refine spec_mono (posQ_compare_spec pb pa hwfb hwfa (by simp only [qLimbs] at hcap; omega)) ?_
          intro c hc
          cases c <;> simp only [cmpRel, absQ, absSignQ, neg_mul, one_mul] at hc ⊢ <;> linarith

theorem q_min_spec (a b : num.Q) (hwfa : QWF a) (hwfb : QWF b)
    (hcap : qLimbs a + qLimbs b < Usize.max) :
    num.Q.min a b ⦃ r =>
      absQ r = min (absQ a) (absQ b) ∧ QWF r ∧ qLimbs r ≤ max (qLimbs a) (qLimbs b) ⦄ := by
  unfold num.Q.min
  apply WP.spec_bind (q_compare_spec a b hwfa hwfb hcap)
  intro c hc
  cases c with
  | Less =>
    rw [q_clone_eq a, spec_ok]
    simp only [cmpRel] at hc
    exact ⟨(min_eq_left (le_of_lt hc)).symm, hwfa, Nat.le_max_left _ _⟩
  | Equal =>
    rw [q_clone_eq a, spec_ok]
    simp only [cmpRel] at hc
    exact ⟨by rw [hc, min_self], hwfa, Nat.le_max_left _ _⟩
  | Greater =>
    rw [q_clone_eq b, spec_ok]
    simp only [cmpRel] at hc
    exact ⟨(min_eq_right (le_of_lt hc)).symm, hwfb, Nat.le_max_right _ _⟩

theorem q_max_spec (a b : num.Q) (hwfa : QWF a) (hwfb : QWF b)
    (hcap : qLimbs a + qLimbs b < Usize.max) :
    num.Q.max a b ⦃ r =>
      absQ r = max (absQ a) (absQ b) ∧ QWF r ∧ qLimbs r ≤ max (qLimbs a) (qLimbs b) ⦄ := by
  unfold num.Q.max
  apply WP.spec_bind (q_compare_spec a b hwfa hwfb hcap)
  intro c hc
  cases c with
  | Less =>
    rw [q_clone_eq b, spec_ok]
    simp only [cmpRel] at hc
    exact ⟨(max_eq_right (le_of_lt hc)).symm, hwfb, Nat.le_max_right _ _⟩
  | Equal =>
    rw [q_clone_eq a, spec_ok]
    simp only [cmpRel] at hc
    exact ⟨by rw [hc, max_self], hwfa, Nat.le_max_left _ _⟩
  | Greater =>
    rw [q_clone_eq a, spec_ok]
    simp only [cmpRel] at hc
    exact ⟨(max_eq_left (le_of_lt hc)).symm, hwfa, Nat.le_max_left _ _⟩

theorem q_scaled_spec (a : num.Q) (by_sign : num.Sign) (by_pq : num.PosQ)
    (hwfa : QWF a) (hwfb : PosQWF by_pq)
    (hcap : 2 * (qLimbs a + posQLimbs by_pq) + 2 < Usize.max) :
    num.Q.scaled a by_sign by_pq ⦃ r =>
      absQ r = absQ a * (absSignQ by_sign * absPosQ by_pq) ∧
      QWF r ∧ qLimbs r ≤ qLimbs a + posQLimbs by_pq ⦄ := by
  unfold num.Q.scaled
  cases a with
  | Zero => simp [absQ, QWF, qLimbs]
  | Of sa pa =>
    apply WP.spec_bind (sign_times_spec sa by_sign)
    intro s hs
    apply WP.spec_bind (posQ_times_spec pa by_pq hwfa hwfb (by simpa [qLimbs] using hcap))
    intro pq ⟨hpqwf, hpqv, hpqlc⟩
    rw [spec_ok]
    refine ⟨?_, hpqwf, by simpa [qLimbs] using hpqlc⟩
    simp only [absQ, hs, hpqv]; ring

theorem q_over_spec (a : num.Q) (by_sign : num.Sign) (by_pq : num.PosQ)
    (hwfa : QWF a) (hwfb : PosQWF by_pq)
    (hcap : 2 * (qLimbs a + posQLimbs by_pq) + 2 < Usize.max) :
    num.Q.over a by_sign by_pq ⦃ r =>
      absQ r = absQ a / (absSignQ by_sign * absPosQ by_pq) ∧
      QWF r ∧ qLimbs r ≤ qLimbs a + posQLimbs by_pq ⦄ := by
  unfold num.Q.over
  apply WP.spec_bind (posQ_reciprocal_spec by_pq hwfb)
  intro rec ⟨hrecwf, hrecv, hreclc⟩
  refine spec_mono (q_scaled_spec a by_sign rec hwfa hrecwf (by omega)) ?_
  rintro r ⟨hrv, hrwf, hrlc⟩
  refine ⟨?_, hrwf, by omega⟩
  rw [hrv, hrecv]
  have hs_inv : absSignQ by_sign = (absSignQ by_sign)⁻¹ := by cases by_sign <;> norm_num [absSignQ]
  rw [div_eq_mul_inv, mul_inv, ← hs_inv]

theorem q_mul_spec (a b : num.Q) (hwfa : QWF a) (hwfb : QWF b)
    (hcap : 2 * (qLimbs a + qLimbs b) + 2 < Usize.max) :
    num.Q.mul a b ⦃ r =>
      absQ r = absQ a * absQ b ∧ QWF r ∧ qLimbs r ≤ qLimbs a + qLimbs b ⦄ := by
  unfold num.Q.mul
  cases b with
  | Zero => simp [absQ, QWF, qLimbs]
  | Of sb pb =>
    refine spec_mono (q_scaled_spec a sb pb hwfa hwfb (by simpa [qLimbs] using hcap)) ?_
    rintro r ⟨hrv, hrwf, hrlc⟩
    exact ⟨by simpa [absQ] using hrv, hrwf, by simpa [qLimbs] using hrlc⟩

theorem q_add_spec (a b : num.Q) (hwfa : QWF a) (hwfb : QWF b)
    (hcap : 2 * (qLimbs a + qLimbs b) + 4 < Usize.max) :
    num.Q.add a b ⦃ r =>
      absQ r = absQ a + absQ b ∧ QWF r ∧ qLimbs r ≤ qLimbs a + qLimbs b + 1 ⦄ := by
  unfold num.Q.add
  cases a with
  | Zero =>
    rw [q_clone_eq b, spec_ok]
    exact ⟨by simp [absQ], hwfb, by omega⟩
  | Of sa pa =>
    cases b with
    | Zero =>
      rw [q_clone_eq (.Of sa pa), spec_ok]
      exact ⟨by simp [absQ], hwfa, by omega⟩
    | Of sb pb =>
      have hda_ne : (absPosMag pa.denom : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hwfa.2.1.2
      have hdb_ne : (absPosMag pb.denom : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hwfb.2.1.2
      have hlc_ab : posQLimbs pa + posQLimbs pb = qLimbs (.Of sa pa) + qLimbs (.Of sb pb) := rfl
      apply WP.spec_bind (posMag_mul_spec pa.numer pb.denom hwfa.1 hwfb.2.1
        (by simp only [qLimbs, posQLimbs] at hcap; omega))
      intro left ⟨hleft_v, hleft_wf, hleft_lc⟩
      apply WP.spec_bind (posMag_mul_spec pb.numer pa.denom hwfb.1 hwfa.2.1
        (by simp only [qLimbs, posQLimbs] at hcap; omega))
      intro right ⟨hright_v, hright_wf, hright_lc⟩
      apply WP.spec_bind (posMag_mul_spec pa.denom pb.denom hwfa.2.1 hwfb.2.1
        (by simp only [qLimbs, posQLimbs] at hcap; omega))
      intro common ⟨hcom_v, hcom_wf, hcom_lc⟩
      have hl_b : limbCount left.mag ≤ qLimbs (.Of sa pa) + qLimbs (.Of sb pb) := by
        simp only [qLimbs, posQLimbs] at *; omega
      have hr_b : limbCount right.mag ≤ qLimbs (.Of sa pa) + qLimbs (.Of sb pb) := by
        simp only [qLimbs, posQLimbs] at *; omega
      have hc_b : limbCount common.mag ≤ qLimbs (.Of sa pa) + qLimbs (.Of sb pb) := by
        simp only [qLimbs, posQLimbs] at *; omega
      have hleft_q : (absPosMag left : ℚ) = (absPosMag pa.numer : ℚ) * (absPosMag pb.denom : ℚ) := by
        exact_mod_cast hleft_v
      have hright_q : (absPosMag right : ℚ) = (absPosMag pb.numer : ℚ) * (absPosMag pa.denom : ℚ) := by
        exact_mod_cast hright_v
      have hcom_q : (absPosMag common : ℚ) = (absPosMag pa.denom : ℚ) * (absPosMag pb.denom : ℚ) := by
        exact_mod_cast hcom_v
      cases sa with
      | Pos =>
        cases sb with
        | Pos =>
          apply WP.spec_bind (posMag_as_mag_spec right)
          intro mr hmr; subst hmr
          apply WP.spec_bind (posMag_plus_spec left right.mag hleft_wf (by omega))
          intro sum ⟨hsum_v, hsum_wf, hsum_lc⟩
          apply WP.spec_bind (posQ_of_spec sum common hsum_wf hcom_wf (by omega))
          intro pq ⟨hpqwf, hpqv, hln, hld⟩
          rw [spec_ok]
          refine ⟨?_, hpqwf, by simp only [qLimbs, posQLimbs]; omega⟩
          simp only [absQ, absSignQ, one_mul]
          rw [hpqv]; unfold absPosQ
          rw [hsum_v, Nat.cast_add]
          change ((absPosMag left : ℚ) + (absPosMag right : ℚ)) / (absPosMag common : ℚ) = _
          rw [hleft_q, hright_q, hcom_q, add_div, mul_div_mul_right _ _ hdb_ne,
              mul_comm (absPosMag pb.numer : ℚ), mul_div_mul_left _ _ hda_ne]
        | Neg =>
          apply WP.spec_bind (posMag_as_mag_spec left)
          intro ml hml; subst hml
          apply WP.spec_bind (posMag_as_mag_spec right)
          intro mr hmr; subst hmr
          apply WP.spec_bind (mag_difference_spec left.mag right.mag (by omega))
          intro diff ⟨hdiff_v, hdiff_wf, hdiff_lc⟩
          refine spec_mono (int_over_spec diff common hdiff_wf hcom_wf (by omega)) ?_
          rintro r ⟨hrv, hrwf, hrlc⟩
          refine ⟨?_, hrwf, by omega⟩
          rw [hrv, hdiff_v]
          simp only [absQ, absSignQ, one_mul, neg_mul]
          unfold absPosQ
          rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
          change ((absPosMag left : ℚ) - (absPosMag right : ℚ)) / (absPosMag common : ℚ) = _
          rw [hleft_q, hright_q, hcom_q, sub_div, mul_div_mul_right _ _ hdb_ne,
              mul_comm (absPosMag pb.numer : ℚ), mul_div_mul_left _ _ hda_ne]
          ring
      | Neg =>
        cases sb with
        | Pos =>
          apply WP.spec_bind (posMag_as_mag_spec right)
          intro mr hmr; subst hmr
          apply WP.spec_bind (posMag_as_mag_spec left)
          intro ml hml; subst hml
          apply WP.spec_bind (mag_difference_spec right.mag left.mag (by omega))
          intro diff ⟨hdiff_v, hdiff_wf, hdiff_lc⟩
          refine spec_mono (int_over_spec diff common hdiff_wf hcom_wf (by omega)) ?_
          rintro r ⟨hrv, hrwf, hrlc⟩
          refine ⟨?_, hrwf, by omega⟩
          rw [hrv, hdiff_v]
          simp only [absQ, absSignQ, one_mul, neg_mul]
          unfold absPosQ
          rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
          change ((absPosMag right : ℚ) - (absPosMag left : ℚ)) / (absPosMag common : ℚ) = _
          rw [hleft_q, hright_q, hcom_q, sub_div, mul_div_mul_right _ _ hdb_ne,
              mul_comm (absPosMag pb.numer : ℚ), mul_div_mul_left _ _ hda_ne]
          ring
        | Neg =>
          apply WP.spec_bind (posMag_as_mag_spec right)
          intro mr hmr; subst hmr
          apply WP.spec_bind (posMag_plus_spec left right.mag hleft_wf (by omega))
          intro sum ⟨hsum_v, hsum_wf, hsum_lc⟩
          apply WP.spec_bind (posQ_of_spec sum common hsum_wf hcom_wf (by omega))
          intro pq ⟨hpqwf, hpqv, hln, hld⟩
          rw [spec_ok]
          refine ⟨?_, hpqwf, by simp only [qLimbs, posQLimbs]; omega⟩
          simp only [absQ, absSignQ, neg_mul, one_mul]
          rw [hpqv]; unfold absPosQ
          rw [hsum_v, Nat.cast_add]
          change -(((absPosMag left : ℚ) + (absPosMag right : ℚ)) / (absPosMag common : ℚ)) = _
          rw [hleft_q, hright_q, hcom_q, add_div, mul_div_mul_right _ _ hdb_ne,
              mul_comm (absPosMag pb.numer : ℚ), mul_div_mul_left _ _ hda_ne]
          ring

theorem q_sub_spec (a b : num.Q) (hwfa : QWF a) (hwfb : QWF b)
    (hcap : 2 * (qLimbs a + qLimbs b) + 4 < Usize.max) :
    num.Q.sub a b ⦃ r =>
      absQ r = absQ a - absQ b ∧ QWF r ∧ qLimbs r ≤ qLimbs a + qLimbs b + 1 ⦄ := by
  unfold num.Q.sub
  apply WP.spec_bind (q_neg_spec b hwfb)
  intro nb ⟨hnbv, hnbwf, hnblc⟩
  refine spec_mono (q_add_spec a nb hwfa hnbwf (by omega)) ?_
  rintro r ⟨hrv, hrwf, hrlc⟩
  exact ⟨by rw [hrv, hnbv]; ring, hrwf, by omega⟩

theorem q_floored_spec (q : num.Q) (hwf : QWF q)
    (hcap : qLimbs q + 2 < Usize.max) :
    num.Q.floored q ⦃ fl =>
      IntWF fl.floor ∧
      absInt fl.floor = ⌊absQ q⌋ ∧
      PartSpec fl.part (absQ q - ((⌊absQ q⌋ : ℤ) : ℚ)) ∧
      intLimbs fl.floor ≤ qLimbs q + 1 ⦄ := by
  unfold num.Q.floored
  cases q with
  | Zero =>
    simp [IntWF, absInt, absQ, PartSpec, intLimbs, qLimbs]
  | Of sign size =>
    have hq_pos : 1 ≤ posQLimbs size := posQLimbs_pos size hwf
    have hd_pos : 0 < absPosMag size.denom := hwf.2.1.2
    have hd_pos_q : (0 : ℚ) < (absPosMag size.denom : ℚ) := by exact_mod_cast hd_pos
    have hd_ne_q : (absPosMag size.denom : ℚ) ≠ 0 := ne_of_gt hd_pos_q
    apply WP.spec_bind (posMag_as_mag_spec size.numer)
    intro mn hmn; subst hmn
    apply WP.spec_bind (mag_div_rem_spec size.numer.mag size.denom hwf.1.1 hwf.2.1
      (by simp only [qLimbs, posQLimbs] at hcap; omega))
    intro parts ⟨hq_wf, hr_wf, hq_lc, _, hr_lc_d, hq_eq, hr_eq⟩
    have heuc_nat : absMag parts.quot * absPosMag size.denom + absMag parts.rem = absPosMag size.numer := by
      rw [hq_eq, hr_eq, Nat.mul_comm]; exact Nat.div_add_mod _ _
    have hrem_lt : absMag parts.rem < absPosMag size.denom := by
      rw [hr_eq]; exact Nat.mod_lt _ hd_pos
    have hpos_decomp : absPosQ size =
        (absMag parts.quot : ℚ) + (absMag parts.rem : ℚ) / (absPosMag size.denom : ℚ) := by
      unfold absPosQ
      have heuc_q : (absPosMag size.numer : ℚ) =
          (absMag parts.quot : ℚ) * (absPosMag size.denom : ℚ) + (absMag parts.rem : ℚ) := by
        exact_mod_cast heuc_nat.symm
      rw [heuc_q, add_div, mul_div_cancel_right₀ _ hd_ne_q]
    apply WP.spec_bind (mag_is_zero_spec parts.rem hr_wf)
    intro bz hbz
    by_cases hbzt : bz = true
    · rw [if_pos hbzt]
      have hr0 : absMag parts.rem = 0 := hbz.mp hbzt
      apply WP.spec_bind (int_of_spec sign parts.quot hq_wf)
      intro fl ⟨hfl_v, hfl_wf, hfl_lc⟩
      rw [spec_ok]
      have hq_eq_fl : absQ (.Of sign size) = (absInt fl : ℚ) := by
        rw [hfl_v, absQ, hpos_decomp, hr0, Nat.cast_zero, zero_div, add_zero]
        push_cast; rw [absSignZ_cast_rat]
      have hfl_floor : ⌊absQ (.Of sign size)⌋ = absInt fl := by
        rw [hq_eq_fl, Int.floor_intCast]
      refine ⟨hfl_wf, hfl_floor.symm, ?_, ?_⟩
      · simp [PartSpec, hq_eq_fl, hfl_floor]
      · simp only [qLimbs, posQLimbs] at *; omega
    · rw [if_neg hbzt]
      have hrpos : 0 < absMag parts.rem := Nat.pos_of_ne_zero (fun h => hbzt (hbz.mpr h))
      have hfrac_pos : (0 : ℚ) < (absMag parts.rem : ℚ) / (absPosMag size.denom : ℚ) :=
        div_pos (by exact_mod_cast hrpos) hd_pos_q
      have hfrac_lt1 : (absMag parts.rem : ℚ) / (absPosMag size.denom : ℚ) < 1 :=
        (div_lt_one hd_pos_q).mpr (by exact_mod_cast hrem_lt)
      apply WP.spec_bind (mag_add_spec parts.rem parts.rem (by simp only [qLimbs, posQLimbs] at hcap; omega))
      intro m1 ⟨hm1_v, hm1_wf, _⟩
      apply WP.spec_bind (posMag_as_mag_spec size.denom)
      intro md hmd; subst hmd
      apply WP.spec_bind (mag_compare_spec m1 size.denom.mag hm1_wf hwf.2.1.1)
      intro c hc
      have h2r : absMag m1 = 2 * absMag parts.rem := by omega
      cases sign with
      | Pos =>
        apply WP.spec_bind (int_of_spec .Pos parts.quot hq_wf)
        intro fl ⟨hfl_v, hfl_wf, hfl_lc⟩
        have hfl_eq : absInt fl = (absMag parts.quot : ℤ) := by
          simp [hfl_v, absSignZ]
        have hq_val : absQ (.Of .Pos size) =
            (absInt fl : ℚ) + (absMag parts.rem : ℚ) / (absPosMag size.denom : ℚ) := by
          simp only [absQ, absSignQ, one_mul, hpos_decomp, hfl_eq, Int.cast_natCast]
        have hfl_floor : ⌊absQ (.Of .Pos size)⌋ = absInt fl := by
          rw [Int.floor_eq_iff]; constructor <;> linarith
        have hfrac_eq : absQ (.Of .Pos size) - ((⌊absQ (.Of .Pos size)⌋ : ℤ) : ℚ) =
            (absMag parts.rem : ℚ) / (absPosMag size.denom : ℚ) := by
          rw [hfl_floor, hq_val]; ring
        cases c with
        | Less =>
          rw [spec_ok]
          simp only [cmpRel, h2r] at hc
          have hlt_half : (absMag parts.rem : ℚ) / (absPosMag size.denom : ℚ) < 1 / 2 := by
            rw [div_lt_div_iff₀ hd_pos_q (by norm_num : (0 : ℚ) < 2)]
            have : (2 : ℚ) * (absMag parts.rem : ℚ) < (absPosMag size.denom : ℚ) := by
              unfold absPosMag; exact_mod_cast hc
            linarith
          exact ⟨hfl_wf, hfl_floor.symm, by simp only [PartSpec, hfrac_eq]; exact ⟨hfrac_pos, hlt_half⟩,
            by simp only [qLimbs, posQLimbs]; omega⟩
        | Equal =>
          rw [spec_ok]
          simp only [cmpRel, h2r] at hc
          have heq_half : (absMag parts.rem : ℚ) / (absPosMag size.denom : ℚ) = 1 / 2 := by
            rw [div_eq_div_iff hd_ne_q (by norm_num : (2 : ℚ) ≠ 0)]
            have : (2 : ℚ) * (absMag parts.rem : ℚ) = (absPosMag size.denom : ℚ) := by
              unfold absPosMag; exact_mod_cast hc
            linarith
          exact ⟨hfl_wf, hfl_floor.symm, by simp [PartSpec, hfrac_eq, heq_half],
            by simp only [qLimbs, posQLimbs]; omega⟩
        | Greater =>
          rw [spec_ok]
          simp only [cmpRel, h2r] at hc
          have hgt_half : (1 : ℚ) / 2 < (absMag parts.rem : ℚ) / (absPosMag size.denom : ℚ) := by
            rw [div_lt_div_iff₀ (by norm_num : (0 : ℚ) < 2) hd_pos_q]
            have : (absPosMag size.denom : ℚ) < (2 : ℚ) * (absMag parts.rem : ℚ) := by
              unfold absPosMag; exact_mod_cast hc
            linarith
          exact ⟨hfl_wf, hfl_floor.symm, by simp only [PartSpec, hfrac_eq]; exact ⟨hgt_half, hfrac_lt1⟩,
            by simp only [qLimbs, posQLimbs]; omega⟩
      | Neg =>
        apply WP.spec_bind posMag_one_spec
        intro pm ⟨hpmv, hpmwf, hpmlc⟩
        apply WP.spec_bind (posMag_plus_spec pm parts.quot hpmwf (by simp only [qLimbs, posQLimbs] at hcap; omega))
        intro pm1 ⟨hpm1v, hpm1wf, hpm1lc⟩
        have hfl_val : absInt (.Of .Neg pm1) = -((absMag parts.quot : ℤ) + 1) := by
          simp only [absInt, hpm1v, hpmv]; omega
        have hq_val : absQ (.Of .Neg size) =
            (absInt (.Of .Neg pm1) : ℚ) + (1 - (absMag parts.rem : ℚ) / (absPosMag size.denom : ℚ)) := by
          simp only [absQ, absSignQ, neg_mul, one_mul, hpos_decomp, hfl_val]
          push_cast; ring
        have hfl_floor : ⌊absQ (.Of .Neg size)⌋ = absInt (.Of .Neg pm1) := by
          rw [Int.floor_eq_iff]; constructor <;> linarith
        have hfrac_eq : absQ (.Of .Neg size) - ((⌊absQ (.Of .Neg size)⌋ : ℤ) : ℚ) =
            1 - (absMag parts.rem : ℚ) / (absPosMag size.denom : ℚ) := by
          rw [hfl_floor, hq_val]; ring
        have hlim_fl : intLimbs (.Of .Neg pm1) ≤ qLimbs (.Of .Neg size) + 1 := by
          simp only [intLimbs, qLimbs, posQLimbs] at *; omega
        cases c with
        | Less =>
          rw [spec_ok]
          simp only [cmpRel, h2r] at hc
          have hlt_half : (absMag parts.rem : ℚ) / (absPosMag size.denom : ℚ) < 1 / 2 := by
            rw [div_lt_div_iff₀ hd_pos_q (by norm_num : (0 : ℚ) < 2)]
            have : (2 : ℚ) * (absMag parts.rem : ℚ) < (absPosMag size.denom : ℚ) := by
              unfold absPosMag; exact_mod_cast hc
            linarith
          exact ⟨hpm1wf, hfl_floor.symm, by simp only [PartSpec, hfrac_eq]; constructor <;> linarith, hlim_fl⟩
        | Equal =>
          rw [spec_ok]
          simp only [cmpRel, h2r] at hc
          have heq_half : (absMag parts.rem : ℚ) / (absPosMag size.denom : ℚ) = 1 / 2 := by
            rw [div_eq_div_iff hd_ne_q (by norm_num : (2 : ℚ) ≠ 0)]
            have : (2 : ℚ) * (absMag parts.rem : ℚ) = (absPosMag size.denom : ℚ) := by
              unfold absPosMag; exact_mod_cast hc
            linarith
          exact ⟨hpm1wf, hfl_floor.symm, by simp only [PartSpec, hfrac_eq]; linarith, hlim_fl⟩
        | Greater =>
          rw [spec_ok]
          simp only [cmpRel, h2r] at hc
          have hgt_half : (1 : ℚ) / 2 < (absMag parts.rem : ℚ) / (absPosMag size.denom : ℚ) := by
            rw [div_lt_div_iff₀ (by norm_num : (0 : ℚ) < 2) hd_pos_q]
            have : (absPosMag size.denom : ℚ) < (2 : ℚ) * (absMag parts.rem : ℚ) := by
              unfold absPosMag; exact_mod_cast hc
            linarith
          exact ⟨hpm1wf, hfl_floor.symm, by simp only [PartSpec, hfrac_eq]; constructor <;> linarith, hlim_fl⟩

end Numbers
end Realization
end SemArb
